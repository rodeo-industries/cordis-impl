(ns cordis
  "Application-scoped named entrypoints, ordered plugin attachments, host-managed
  declarative resources, and plugin loading."
  (:require [clojure.set :as set]
            [cordis.plugin-files :as files]
            [cordis.registry :as registry]
            [cordis.resources :as resources])
  (:import [java.util.concurrent.atomic AtomicLong]))

(def ^:dynamic ^:private *edits* [])
(def ^:dynamic ^:private *evaluation* nil)
(def ^:private default-generation-budget 256)

(defn- evaluation-value [k caller]
  (when-not (and *evaluation* (identical? (Thread/currentThread) (:thread @*evaluation*)))
    (throw (ex-info (str caller " can only be called while evaluating a file plugin") {})))
  (get (vswap! *evaluation* assoc :app-bound? true) k))

(defn current-lookup
  "Return the entrypoint-value function for the application currently evaluating a file plugin."
  []
  (evaluation-value :lookup "cordis/current-lookup"))

(defn current-resource
  "Return an inert, application-bound handle reference to the host-managed
  resource `id` for use in runtime callbacks of the plugin currently being evaluated."
  [id]
  (when-not (keyword? id)
    (throw (ex-info "Expected a resource keyword ID" {:resource-id id})))
  (let [make-ref (evaluation-value :make-resource-ref "cordis/current-resource")]
    (make-ref id)))

(defn current-host-config
  "Return the immutable host-injected configuration map (or key lookup) for the
  application currently evaluating a plugin."
  ([] (evaluation-value :host-config "cordis/current-host-config"))
  ([k] (get (current-host-config) k))
  ([k not-found] (get (current-host-config) k not-found)))

(defn with-resource
  "Execute `(f handle)` while holding an epoch-pinned external lease on resource
  `id` (or on a resource ref returned by `cordis/current-resource`)."
  ([res-ref f]
   ((:with-resource res-ref) f))
  ([app id f]
   ((:with-resource app) id f)))

(defn ^:no-doc with-aot-evaluation-scope
  "Run zero-arg `f` inside a stub plugin evaluation scope matching the exact
  live resource-ref shape, for build-time AOT compilation and AppCDS training."
  [f]
  (let [stub-ref (fn [id]
                   {:resource-id id
                    :value (fn [] nil)
                    :with-resource (fn [_] nil)
                    :submit-leased! (fn [_] nil)
                    :schedule-once-leased! (fn [_ _] nil)
                    :schedule-periodic-leased! (fn [_ _ _] nil)})
        scope (volatile! {:thread (Thread/currentThread)
                          :lookup (fn [_] (fn [& _] nil))
                          :make-resource-ref stub-ref
                          :host-config {}})]
    (try
      (binding [*evaluation* scope]
        (f))
      (finally
        (vreset! scope nil)))))

(defn- editing? [snapshot]
  (some #(identical? snapshot @%) *edits*))

(def ^:private gen-ns-refs
  "Process-wide ref-count of Cordis-created temporary generation namespaces:
  `{ns-sym {:ns ^clojure.lang.Namespace ns-obj :claims #{claim-token ...}}}`.
  Only namespaces created by Cordis evaluation enter this map, each claim uses
  a unique token, and final removal checks `Namespace` object identity so forged
  external metadata or stale symbols can never remove a live or replacement ns."
  (atom {}))

(defn- remove-gen-ns!
  "Idempotently remove temporary JVM plugin generation namespace `gen-ns` only
  when `(find-ns gen-ns)` is still the exact `Namespace` instance `ns-obj`."
  [gen-ns ns-obj]
  (when (and (symbol? gen-ns)
             (some? ns-obj)
             (identical? (find-ns gen-ns) ns-obj))
    (try (remove-ns gen-ns) (catch Throwable _ nil))))

(defn- record-claim! [gen-ns-state tx-claims gen-ns token]
  (swap! gen-ns-state update-in [:claims gen-ns] (fnil conj #{}) token)
  (when tx-claims
    (vswap! tx-claims conj [gen-ns token]))
  [gen-ns token])

(defn- register-gen-ns! [gen-ns-state tx-claims gen-ns]
  (when-let [ns-obj (when (symbol? gen-ns) (find-ns gen-ns))]
    (let [token (Object.)]
      (swap! gen-ns-refs
             (fn [refs]
               (let [entry (get refs gen-ns)]
                 (if (and entry (identical? (:ns entry) ns-obj))
                   (update-in refs [gen-ns :claims] conj token)
                   (assoc refs gen-ns {:ns ns-obj :claims #{token}})))))
      (record-claim! gen-ns-state tx-claims gen-ns token))))

(defn- claim-shared-gen-ns! [gen-ns-state tx-claims gen-ns]
  (when-let [ns-obj (when (symbol? gen-ns) (find-ns gen-ns))]
    (let [token (Object.)
          m (swap! gen-ns-refs
                   (fn [refs]
                     (let [entry (get refs gen-ns)]
                       (if (and entry (identical? (:ns entry) ns-obj))
                         (update-in refs [gen-ns :claims] conj token)
                         refs))))]
      (when (contains? (get-in m [gen-ns :claims]) token)
        (record-claim! gen-ns-state tx-claims gen-ns token)))))

(defn- release-claim! [gen-ns token]
  (when (and (symbol? gen-ns) (some? token))
    (let [[prev next-m]
          (swap-vals! gen-ns-refs
                      (fn [refs]
                        (if-let [{:keys [claims] :as entry} (get refs gen-ns)]
                          (if (contains? claims token)
                            (let [rem (disj claims token)]
                              (if (empty? rem)
                                (dissoc refs gen-ns)
                                (assoc refs gen-ns (assoc entry :claims rem))))
                            refs)
                          refs)))]
      (when-let [prev-entry (get prev gen-ns)]
        (when (and (contains? (:claims prev-entry) token)
                   (not (contains? next-m gen-ns)))
          (remove-gen-ns! gen-ns (:ns prev-entry)))))))

(defn- live-gen-namespaces
  "Collect all temporary JVM generation namespace symbols currently referenced by
  live handles, cached file definitions, or active memory plugin entries."
  [state]
  (let [from-handles (keep (comp registry/plugin-gen-ns :plugin val) (:handles state))
        from-defs (keep (comp registry/plugin-gen-ns val) (:definitions state))
        from-entries (keep (comp registry/plugin-gen-ns :descriptor val) (:plugin-entries state))]
    (into #{} (concat from-handles from-defs from-entries))))

(defn- clear-retired-memory-descriptors [state retired-plugin-ids]
  (reduce (fn [st rid]
            (if (= :memory (get-in st [:plugin-entries rid :origin]))
              (assoc-in st [:plugin-entries rid :descriptor] nil)
              st))
          state
          retired-plugin-ids))

(defn- retire-claims! [gen-ns-state pairs]
  (when (seq pairs)
    (swap! gen-ns-state
           (fn [gs]
             (reduce (fn [acc [ns-sym tok]]
                       (let [rem (disj (get-in acc [:claims ns-sym] #{}) tok)]
                         (-> (if (empty? rem)
                               (update acc :claims dissoc ns-sym)
                               (assoc-in acc [:claims ns-sym] rem))
                             (update :retired conj [ns-sym tok]))))
                     gs
                     pairs)))))

(defn- retire-ns-claims! [gen-ns-state ns-syms]
  (when (seq ns-syms)
    (swap! gen-ns-state
           (fn [gs]
             (reduce (fn [acc ns-sym]
                       (let [toks (get-in acc [:claims ns-sym])]
                         (if (seq toks)
                           (-> acc
                               (update :claims dissoc ns-sym)
                               (update :retired into (map (fn [t] [ns-sym t]) toks)))
                           acc)))
                     gs
                     ns-syms)))))

(defn- sweep-retired-gen-ns!
  "Reclaim retired generation claims without acquiring the snapshot edit monitor.
  Checks `active-commits == 0` AND snapshots retired candidates together under
  `gen-ns-lock` (which also guards edit admission), so concurrent edits, leases,
  or stop tasks can never lose a live generation to an older sweep."
  [snapshot gen-ns-state gen-ns-lock ^AtomicLong active-commits resource-manager]
  (when (seq (:retired @gen-ns-state))
    (let [reclaimed
          (locking gen-ns-lock
            (when (zero? (.get active-commits))
              (let [st @snapshot
                    gs @gen-ns-state
                    candidates (:retired gs)]
                ;; Read snapshot BEFORE settlement: close/publish sets :retiring? true
                ;; BEFORE mutating snapshot, so any sweep that observes a closed/updated
                ;; snapshot is guaranteed to observe :retiring? true while stops are pending.
                (when (and (seq candidates)
                           ((:settled? resource-manager)))
                  (let [closed? (or (:closed? st) (:closed? gs))
                        live (if closed? #{} (live-gen-namespaces st))
                        eligible? (fn [claims [ns-sym _]]
                                    (or closed?
                                        (not (contains? live ns-sym))
                                        ;; Redundant retired token while another active claim still protects ns-sym
                                        (boolean (seq (get claims ns-sym)))))
                        [prev next-m]
                        (swap-vals! gen-ns-state
                                    (fn [{:keys [claims retired pinned] :as gs}]
                                      (let [elig (filterv #(eligible? claims %) (set/intersection retired candidates))]
                                        (cond-> (if (seq elig)
                                                  (update gs :retired set/difference (set elig))
                                                  gs)
                                          (and closed? (seq pinned)) (assoc :pinned {})))))
                        elig (set/difference (:retired prev) (:retired next-m))
                        pin-reclaim (when (and closed? (seq (:pinned prev)) (empty? (:pinned next-m)))
                                      (seq (:pinned prev)))]
                    (into (vec elig) pin-reclaim))))))]
      (doseq [[ns-sym tok] reclaimed]
        (release-claim! ns-sym tok)))))

(defn- pin-gen-ns-locked! [snapshot gen-ns-state gns]
  (when (and gns (not (:closed? @gen-ns-state)) (not (:closed? @snapshot)))
    (if-let [existing-tok (get-in @gen-ns-state [:pinned gns])]
      [gns existing-tok]
      (when-let [[_ tok :as pair] (claim-shared-gen-ns! gen-ns-state nil gns)]
        (if (or (:closed? @gen-ns-state) (:closed? @snapshot))
          (do
            (retire-claims! gen-ns-state [pair])
            (release-claim! gns tok)
            nil)
          (do
            (swap! gen-ns-state
                   (fn [gs]
                     (let [rem (disj (get-in gs [:claims gns] #{}) tok)]
                       (-> (if (empty? rem)
                             (update gs :claims dissoc gns)
                             (assoc-in gs [:claims gns] rem))
                           (assoc-in [:pinned gns] tok)))))
            pair))))))

(defn- pin-exported-descriptor! [snapshot gen-ns-state gen-ns-lock desc]
  (let [m (when (instance? clojure.lang.IMeta desc) (meta desc))
        gns (when (and (= :file (::origin m))
                       (nil? (::application m)))
              (registry/plugin-gen-ns desc))]
    (if gns
      (when (locking gen-ns-lock (pin-gen-ns-locked! snapshot gen-ns-state gns))
        desc)
      desc)))

(defn- commit!
  [{:keys [snapshot gen-ns-state gen-ns-lock ^AtomicLong active-commits resource-manager]} change]
  ;; Installers and file evaluation run once. Readers continue to see the last
  ;; publication while the writer computes its successor.
  (when (editing? snapshot)
    (throw (ex-info "Nested application edit" {})))
  (locking snapshot
    (let [scope (volatile! snapshot)
          tx-claims (volatile! [])
          committed? (volatile! false)]
      ;; Serialize edit admission with sweep's active-commits check under gen-ns-lock
      ;; (installer execution remains outside gen-ns-lock).
      (locking gen-ns-lock
        (.incrementAndGet active-commits))
      ;; Futures convey bindings. Expired scopes release their application and
      ;; drop out when a future starts another edit.
      (binding [*edits* (conj (filterv deref *edits*) scope)]
        (try
          (let [prev-state @snapshot
                prev-gen-ns (live-gen-namespaces prev-state)
                _ ((:verify-edit-phase! resource-manager))
                [next-state result] (change prev-state tx-claims)
                next-gen-ns (live-gen-namespaces next-state)
                desired (registry/desired-resources next-state)
                has-cur? ((:has-current? resource-manager))
                publish-fn (fn []
                             (reset! snapshot next-state)
                             (vreset! committed? true)
                             result)
                out (if (or (seq desired) has-cur?)
                      ((:reconcile-commit! resource-manager) desired publish-fn)
                      ((:commit-no-resources! resource-manager) publish-fn))
                retired-now (set/difference prev-gen-ns next-gen-ns)]
            (retire-ns-claims! gen-ns-state retired-now)
            ;; Pin exported non-app-bound file descriptors AFTER commit succeeds while
            ;; active-commits > 0 so failed commits never leak pins and sweeps cannot race.
            (when (some? out)
              (when-not (pin-exported-descriptor! snapshot gen-ns-state gen-ns-lock out)
                (throw (ex-info "Application is closing while exporting plugin descriptor"
                                {:reason :app-closing}))))
            out)
          (catch Throwable cause
            (when-not @committed?
              (retire-claims! gen-ns-state @tx-claims))
            (throw cause))
          (finally
            (vreset! scope nil)
            (when (zero? (locking gen-ns-lock (.decrementAndGet active-commits)))
              (sweep-retired-gen-ns! snapshot gen-ns-state gen-ns-lock active-commits resource-manager))))))))

(defn- edit! [app-ctx f & args]
  (commit! app-ctx (fn [state _] [(apply f state args) nil])))

(defn- check-generation-budget! [state budget]
  (let [used (long (or (:authored-generations state) 0))]
    (when (and budget (>= used (long budget)))
      (throw (ex-info (str "In-memory plugin generation budget exhausted (" budget ")")
                      {:reason :budget-exceeded :budget budget :used used})))))

(defn- evict-definitions [definitions id]
  (reduce-kv (fn [m k v] (if (= id (first k)) m (assoc m k v))) {} definitions))

(defn- put-memory-entry [state id source descriptor revision]
  (-> state
      (update :definitions evict-definitions id)
      (assoc-in [:plugin-entries id]
                {:id id :origin :memory :path nil :source source
                 :descriptor descriptor :revision revision})))

(defn- put-file-entry [state id file revision]
  (assoc-in state [:plugin-entries id]
            {:id id :origin :file :path file
             :source nil :descriptor nil :revision revision}))

(defn- attached-handles [state id]
  (->> (:handles state)
       (keep (fn [[handle {:keys [source-id order]}]]
               (when (= id source-id) [order handle])))
       (sort-by first)
       (mapv second)))

(defn- handle-placement [state handle]
  (let [info (get-in state [:handles handle])]
    (if (:has-override? info) {:override (:override info)} {})))

(defn- check-forbid-targets! [id plugin placements forbid-targets op]
  (when (seq forbid-targets)
    (doseq [pl placements]
      (when-let [bad (some forbid-targets (registry/plugin-target-keys plugin pl))]
        (throw (ex-info (str "Plugin " id " cannot target protected entrypoint " bad)
                        {:reason :forbidden :target bad :plugin-id id :op op}))))))

(defn- check-forbid-targets-for-handles! [state id plugin handles forbid-targets op]
  (check-forbid-targets! id plugin (map #(handle-placement state %) handles) forbid-targets op))

(defn- evaluate-in-scope!
  "Evaluate plugin source via `eval-fn` inside an application-bound evaluation
  scope, tagging origin/app/generation metadata and wrapping recoverable errors."
  [ctx origin id action-verb err-data eval-fn on-evaluated]
  (let [{:keys [lookup make-resource-ref host-config]} ctx
        scope (volatile! {:thread (Thread/currentThread)
                          :lookup lookup
                          :make-resource-ref make-resource-ref
                          :host-config host-config})]
    (try
      (binding [*evaluation* scope]
        (eval-fn
          (fn [{:keys [descriptor gen-ns]}]
            (let [app-bound? (:app-bound? @scope)
                  _ (vreset! scope nil)
                  eff-gen-ns (or gen-ns (registry/plugin-gen-ns descriptor))
                  plugin (cond-> (vary-meta (registry/file-plugin id descriptor) assoc ::origin origin)
                           app-bound? (vary-meta assoc ::application lookup)
                           eff-gen-ns (vary-meta assoc :cordis/gen-ns eff-gen-ns))]
              (on-evaluated plugin eff-gen-ns)))))
      (catch Throwable cause
        (if (registry/recoverable-throwable? cause)
          (throw (ex-info (str "Could not " action-verb " " id ". "
                               (or (ex-message cause) (.getSimpleName (class cause))))
                          (merge (ex-data cause) {:plugin-id id} err-data)
                          cause))
          (throw cause)))
      (finally (vreset! scope nil)))))

(defn- next-file-revision [entry reload?]
  (cond
    (and entry (or reload? (= :memory (:origin entry)))) (inc (long (or (:revision entry) 0)))
    entry (long (or (:revision entry) 1))
    :else 1))

(defn- eval-and-apply-plugin!
  "Evaluate plugin source in scope, register its generation namespace, run any
  pre-commit check, optionally reload live attachments, and pass `[state plugin]`
  to `on-ready`."
  [state ctx origin id action-verb err-data reload? check-plugin! eval-fn on-ready]
  (evaluate-in-scope!
    ctx origin id action-verb err-data eval-fn
    (fn [plugin eff-gen-ns]
      (when eff-gen-ns
        (register-gen-ns! (:gen-ns-state ctx) (:tx-claims ctx) eff-gen-ns))
      (when check-plugin! (check-plugin! plugin))
      (let [next-state (if reload? (registry/reload-attachments state id plugin) state)]
        (on-ready next-state plugin)))))

(defn- eval-opts-for [{:keys [max-source-bytes]}]
  (cond-> {} (some? max-source-bytes) (assoc :max-source-bytes max-source-bytes)))

(defn- load-definition
  ([state [id file] reload? ctx accept]
   (load-definition state [id file] reload? ctx nil accept))
  ([state [id file] reload? ctx check-plugin! accept]
   (let [cache-key [id file]
         entry (get-in state [:plugin-entries id])]
     ;; Defense-in-depth: never overwrite an attached :memory plugin with a :file entry.
     (when (and (= :memory (:origin entry))
                (seq (attached-handles state id)))
       (throw (ex-info (str "Plugin " id " is already attached as an in-memory plugin")
                       {:reason :conflict :plugin-id id})))
     ;; Another writer may have filled the cache since the caller observed a miss.
     (if-let [cached (when-not reload? (get (:definitions state) cache-key))]
       (do
         (when check-plugin! (check-plugin! cached))
         (accept (put-file-entry state id file (next-file-revision entry false)) cached))
       (let [next-rev (next-file-revision entry reload?)
             eval-opts (eval-opts-for ctx)]
         (eval-and-apply-plugin!
           state ctx :file id (if reload? "reload" "load") {:file (str file)} reload? check-plugin!
           #(files/evaluate-checked file eval-opts %)
           (fn [next-state plugin]
             (accept (-> next-state
                         (assoc-in [:definitions cache-key] plugin)
                         (put-file-entry id file next-rev))
                     plugin))))))))

(defn- evaluate-memory-plugin
  ([state id source-str reload? budget ctx accept]
   (evaluate-memory-plugin state id source-str reload? budget ctx nil accept))
  ([state id source-str reload? budget ctx check-plugin! accept]
   (let [eval-opts (eval-opts-for ctx)]
     (files/validate-plugin-id id)
     (check-generation-budget! state budget)
     (eval-and-apply-plugin!
       state ctx :memory id (if reload? "reload" "define") {:origin :memory} reload? check-plugin!
       #(files/evaluate-source-checked source-str (str "<memory:" id ">") eval-opts %)
       (fn [next-state plugin]
         (accept (update next-state :authored-generations (fnil inc 0))
                 plugin))))))

(defn- phases-by-plugin-id [state]
  (reduce (fn [m {:keys [source-id phase]}]
            (if source-id
              (update m source-id (fnil conj #{}) phase)
              m))
          {}
          (registry/list-fibers state)))

(defn- plugin-phase-summary [phases]
  {:attached? (boolean (seq phases))
   :active? (and (boolean (seq phases)) (every? #{:active} phases))
   :phases (vec (sort phases))})

(defn- list-plugin-rows [state row-fn]
  (let [phases-by-id (phases-by-plugin-id state)]
    (mapv (fn [[id entry]]
            (row-fn id entry (plugin-phase-summary (get phases-by-id id #{}))))
          (sort-by key (:plugin-entries state)))))

(defn- list-loaded-plugins [state]
  (list-plugin-rows state
    (fn [id entry summary]
      (let [mem? (= :memory (:origin entry))
            base (merge {:id id :file (when-not mem? (some-> (:path entry) str))} summary)]
        (cond-> base
          mem? (assoc :origin :memory :revision (long (or (:revision entry) 1))))))))

(defn- list-plugin-entries [state]
  (list-plugin-rows state
    (fn [id entry summary]
      (merge {:id id
              :origin (or (:origin entry) :file)
              :file (some-> (:path entry) str)
              :revision (long (or (:revision entry) 1))}
             summary))))

(defn- plugin-key [{:keys [config]} id]
  (let [dirs (or (:plugin-path config) (files/environment-path))
        file (files/resolve-file dirs id)]
    [id file]))

(defn- attach-at! [{:keys [lookup gen-ns-state] :as app-ctx} plugin placement]
  (let [m (meta plugin)]
    (when-let [owner (::application m)]
      (when-not (identical? owner lookup)
        (throw (ex-info "Load the app-bound file plugin in the receiving application"
                        {:plugin-id (:cordis/source-id m)}))))
    (let [handle (Object.)
          source-id (:cordis/source-id m)
          p-origin (::origin m)
          p-gen-ns (registry/plugin-gen-ns plugin)]
      (commit! app-ctx
        (fn [state tx-claims]
          (when (and source-id p-origin)
            (when-let [entry (get-in state [:plugin-entries source-id])]
              (when (not= p-origin (:origin entry))
                (throw (ex-info (str "Plugin " source-id " descriptor origin " (name p-origin)
                                     " conflicts with active entry origin " (name (:origin entry)))
                                {:reason :conflict :plugin-id source-id})))))
          (when (and p-gen-ns (not (seq (get-in @gen-ns-state [:claims p-gen-ns]))))
            (let [claimed (claim-shared-gen-ns! gen-ns-state tx-claims p-gen-ns)]
              (when (and p-origin (nil? claimed))
                (throw (ex-info (str "Descriptor generation namespace " p-gen-ns " is no longer live")
                                {:reason :expired-descriptor :plugin-id source-id :gen-ns p-gen-ns})))))
          [(registry/attach state plugin handle placement) handle])))))

(defn- detach-with-report! [app-ctx handle options]
  (commit! app-ctx
    (fn [state _]
      (let [{next-state :state
             :keys [retired-handles affected-plugin-ids retired-plugin-ids]}
            (registry/detach-with-report state handle (if (nil? options) {} options))
            next-state (clear-retired-memory-descriptors next-state retired-plugin-ids)]
        [next-state
         {:retired-handles retired-handles
          :affected-plugin-ids affected-plugin-ids
          :retired-plugin-ids retired-plugin-ids}]))))

(defn- load-plugin* [{:keys [snapshot gen-ns-state gen-ns-lock resource-manager eval-ctx] :as app-ctx} id]
  (let [state @snapshot
        entry (get-in state [:plugin-entries id])
        editing (editing? snapshot)
        open? (and (not (:closed? state))
                   ((:admitting-open? resource-manager)))]
    (or (when (and open?
                   (= :memory (:origin entry))
                   (:descriptor entry)
                   (seq (attached-handles state id)))
          (:descriptor entry))
        ;; Installers may read an already cached descriptor without
        ;; starting a nested edit to the published inventory.
        (when (and open?
                   (or editing (and (= :file (:origin entry)) (some? (:path entry)))))
          (try
            (let [[_ file] (plugin-key app-ctx id)]
              (when (or editing (= file (:path entry)))
                (when-let [cached (get (:definitions state) [id file])]
                  (pin-exported-descriptor! snapshot gen-ns-state gen-ns-lock cached))))
            (catch Exception _ nil)))
        (commit! app-ctx
          (fn [state tx-claims]
            (let [entry (get-in state [:plugin-entries id])]
              (if (and (= :memory (:origin entry))
                       (:descriptor entry)
                       (seq (attached-handles state id)))
                [state (:descriptor entry)]
                (load-definition state (plugin-key app-ctx id) false (assoc eval-ctx :tx-claims tx-claims) vector))))))))

(defn- define-plugin!* [{:keys [budget eval-ctx] :as app-ctx} id source-str opts]
  (files/validate-plugin-id id)
  (let [opts (if (nil? opts) {} opts)]
    (registry/check-fields opts #{:placement :target :forbid-targets})
    (when (and (contains? opts :placement) (contains? opts :target))
      (throw (ex-info "Cannot specify both :placement and :target in define-plugin! options"
                      {:reason :invalid-option :options opts})))
    (let [forbid-targets (:forbid-targets opts)
          placement
          (cond
            (contains? opts :placement)
            (let [p (:placement opts)]
              (if (nil? p) {} (do (registry/check-fields p #{:override}) p)))
            (contains? opts :target) {:override (:target opts)}
            :else {})
          handle (Object.)]
      (commit! app-ctx
        (fn [state tx-claims]
          (let [existing (get-in state [:plugin-entries id])]
            (when (seq (attached-handles state id))
              (throw (ex-info (str "Plugin " id " is already defined and attached; use reload-plugin-source! to edit")
                              {:reason :conflict :plugin-id id :revision (:revision existing)})))
            (let [next-rev (inc (long (or (:revision existing) 0)))]
              (evaluate-memory-plugin state id source-str false budget (assoc eval-ctx :tx-claims tx-claims)
                (when (seq forbid-targets)
                  #(check-forbid-targets! id % [placement] forbid-targets :define-plugin!))
                (fn [next-state plugin]
                  (let [attached (registry/attach next-state plugin handle placement)]
                    [(put-memory-entry attached id source-str plugin next-rev)
                     {:id id :origin :memory :revision next-rev :handle handle}]))))))))))

(defn- reload-memory-state
  [{:keys [budget eval-ctx]} state id source-str expected-revision forbid-targets tx-claims]
  (let [entry (get-in state [:plugin-entries id])]
    (when-not (and entry (seq (attached-handles state id)))
      (throw (ex-info (str "Plugin " id " is not currently attached")
                      {:reason :not-found :plugin-id id})))
    (when (and (some? expected-revision) (not (== expected-revision (long (:revision entry)))))
      (throw (ex-info (str "Revision conflict for " id ": expected " expected-revision ", current " (:revision entry))
                      {:reason :revision-conflict :plugin-id id :revision (:revision entry)})))
    (let [next-rev (inc (long (:revision entry)))
          handles (attached-handles state id)]
      (evaluate-memory-plugin state id source-str true budget (assoc eval-ctx :tx-claims tx-claims)
        (when (seq forbid-targets)
          #(check-forbid-targets-for-handles! state id % handles forbid-targets :reload-plugin-source!))
        (fn [next-state plugin]
          [(put-memory-entry next-state id source-str plugin next-rev)
           {:id id :origin :memory :revision next-rev}])))))

(defn- reload-plugin-source!* [app-ctx id source-str opts]
  (files/validate-plugin-id id)
  (let [opts (if (nil? opts) {} opts)]
    (registry/check-fields opts #{:expected-revision :forbid-targets})
    (let [expected-revision (:expected-revision opts)
          forbid-targets (:forbid-targets opts)]
      (when-not (or (nil? expected-revision) (integer? expected-revision))
        (throw (ex-info "Expected an integer :expected-revision"
                        {:reason :invalid-option :expected-revision expected-revision})))
      (commit! app-ctx
        (fn [state tx-claims]
          (reload-memory-state app-ctx state id source-str expected-revision forbid-targets tx-claims))))))

(defn- detach-plugin-with-report!* [app-ctx id opts]
  (let [opts (if (nil? opts) {} opts)
        _ (registry/check-fields opts #{:cascade? :forbid-retire-plugins})
        forbid-retire (:forbid-retire-plugins opts)
        reg-opts (dissoc opts :forbid-retire-plugins)]
    (commit! app-ctx
      (fn [state _]
        (let [handles (attached-handles state id)]
          (when-not (seq handles)
            (throw (ex-info (str "Plugin " id " has no attached handles to detach")
                            {:reason :not-found :plugin-id id})))
          (let [{next-state :state
                 :keys [retired-handles affected-plugin-ids retired-plugin-ids]}
                (registry/detach-handles-with-report state handles reg-opts)]
            (when-let [blocked (and (seq forbid-retire) (some forbid-retire retired-plugin-ids))]
              (throw (ex-info (str "Detaching " id " would retire protected plugin " blocked)
                              {:reason :forbidden :plugin-id blocked :op :detach-plugin!})))
            (let [next-state (-> (clear-retired-memory-descriptors next-state retired-plugin-ids)
                                 (update :definitions
                                         (fn [defs]
                                           (reduce evict-definitions defs retired-plugin-ids))))]
              [next-state
               {:id id
                :detached? true
                :retired-handles retired-handles
                :affected-plugin-ids affected-plugin-ids
                :retired-plugin-ids retired-plugin-ids}])))))))

(defn- plugin-checkpoint* [{:keys [snapshot gen-ns-state gen-ns-lock] :as app-ctx} id]
  (let [captured
        (locking gen-ns-lock
          (let [state @snapshot
                {:keys [descriptor source origin]} (get-in state [:plugin-entries id])
                handles (attached-handles state id)]
            (when (and (not (:closed? @gen-ns-state))
                       (not (:closed? state))
                       (= origin :memory)
                       descriptor
                       (seq handles))
              (let [placements (mapv #(handle-placement state %) handles)
                    cap-gen-ns (registry/plugin-gen-ns descriptor)]
                (if-not cap-gen-ns
                  {:descriptor descriptor :source source :placements placements :cap-gen-ns nil}
                  (when (pin-gen-ns-locked! snapshot gen-ns-state cap-gen-ns)
                    {:descriptor descriptor :source source :placements placements :cap-gen-ns cap-gen-ns}))))))]
    (when-let [{:keys [descriptor source placements cap-gen-ns]} captured]
      (fn restore! []
        (commit! app-ctx
          (fn [state tx-claims]
            (when (and cap-gen-ns (not (seq (get-in @gen-ns-state [:claims cap-gen-ns]))))
              (when-not (claim-shared-gen-ns! gen-ns-state tx-claims cap-gen-ns)
                (throw (ex-info (str "Checkpoint generation namespace " cap-gen-ns " is no longer live")
                                {:reason :expired-descriptor :plugin-id id :gen-ns cap-gen-ns}))))
            (let [revision (inc (long (or (get-in state [:plugin-entries id :revision]) 0)))
                  next-state (registry/restore-attachments state id descriptor placements)]
              [(put-memory-entry next-state id source descriptor revision)
               {:id id :revision revision}])))))))

(defn- close-app!* [{:keys [snapshot gen-ns-state gen-ns-lock active-commits resource-manager]} opts]
  (let [summary ((:close-app! resource-manager)
                 (assoc (or opts {})
                        :on-withdraw! (fn []
                                        (swap! snapshot
                                               (fn [s]
                                                 (-> s
                                                     (assoc :closed? true :definitions {})
                                                     (update :plugin-entries
                                                             (fn [entries]
                                                               (reduce-kv
                                                                 (fn [m k v]
                                                                   (assoc m k (assoc v :descriptor nil)))
                                                                 {} entries)))))))))]
    (locking gen-ns-lock
      (swap! gen-ns-state
             (fn [{:keys [claims pinned] :as gs}]
               (let [all-claims (mapcat (fn [[ns-sym toks]]
                                          (map (fn [t] [ns-sym t]) toks))
                                        claims)]
                 (-> gs
                     (assoc :closed? true :claims {} :pinned {})
                     (update :retired into (concat all-claims (seq pinned))))))))
    (sweep-retired-gen-ns! snapshot gen-ns-state gen-ns-lock active-commits resource-manager)
    summary))

(defn- reload-plugin!* [{:keys [eval-ctx] :as app-ctx} id opts]
  (let [opts (if (nil? opts) {} opts)
        _ (registry/check-fields opts #{:forbid-targets})
        forbid-targets (:forbid-targets opts)]
    (commit! app-ctx
      (fn [state tx-claims]
        (let [entry (get-in state [:plugin-entries id])]
          (if (and (= :memory (:origin entry)) (string? (:source entry)))
            (reload-memory-state app-ctx state id (:source entry) nil forbid-targets tx-claims)
            (let [handles (attached-handles state id)]
              (load-definition state (plugin-key app-ctx id) true (assoc eval-ctx :tx-claims tx-claims)
                (when (seq forbid-targets)
                  #(check-forbid-targets-for-handles! state id % handles forbid-targets :reload-plugin!))
                vector))))))))

(defn- register-plugin!* [{:keys [eval-ctx] :as app-ctx} id opts]
  (let [opts (if (nil? opts) {} opts)
        _ (registry/check-fields opts #{:forbid-targets})
        forbid-targets (:forbid-targets opts)
        handle (Object.)]
    (commit! app-ctx
      (fn [state tx-claims]
        (when (and (= :memory (get-in state [:plugin-entries id :origin]))
                   (seq (attached-handles state id)))
          (throw (ex-info (str "Plugin " id " is already attached as an in-memory plugin; detach it before registering from disk")
                          {:reason :conflict :plugin-id id})))
        (load-definition state (plugin-key app-ctx id) false (assoc eval-ctx :tx-claims tx-claims)
          (when (seq forbid-targets)
            #(check-forbid-targets! id % [{}] forbid-targets :register-plugin!))
          (fn [next-state plugin]
            [(registry/attach next-state plugin handle {})
             handle]))))))

(defn application
  "Create an independent application and return its bound operations.
  Options:
  :plugin-path       ordered vector of directories overriding CORDIS_PLUGIN_PATH
  :generation-budget bounds in-memory authored plugin evaluations (default 256)
  :resource-adapters map of additional custom resource adapters {kw adapter}
  :drain-timeout-ms  default drain timeout in ms (default 5000)
  :max-source-bytes  streaming byte cap when reading plugin source files
  :host-config       immutable host-injected config map readable via current-host-config"
  ([] (application {}))
  ([config]
   (registry/check-fields config #{:plugin-path :generation-budget :resource-adapters
                                   :drain-timeout-ms :host-config :max-source-bytes})
   (when (contains? config :plugin-path) (files/check-path (:plugin-path config)))
   (when (contains? config :generation-budget)
     (when-not (or (nil? (:generation-budget config)) (pos-int? (:generation-budget config)))
       (throw (ex-info "Expected a positive integer :generation-budget" {:generation-budget (:generation-budget config)}))))
   (when (contains? config :max-source-bytes)
     (when-not (pos-int? (:max-source-bytes config))
       (throw (ex-info "Expected a positive integer :max-source-bytes"
                       {:reason :invalid-option :max-source-bytes (:max-source-bytes config)}))))
   (let [budget (if (contains? config :generation-budget) (:generation-budget config) default-generation-budget)
         max-source-bytes (:max-source-bytes config)
         host-config (or (:host-config config) {})
         gen-ns-lock (Object.)
         active-commits (AtomicLong. 0)
         gen-ns-state (atom {:claims {} :retired #{} :pinned {} :closed? false})
         snapshot (atom (assoc registry/initial
                               :definitions {}
                               :plugin-entries {}
                               :closed? false
                               :authored-generations 0))
         rm-ref (volatile! nil)
         resource-manager (resources/make-resource-manager
                            {:adapters (:resource-adapters config)
                             :default-drain-timeout-ms (:drain-timeout-ms config)
                             :on-drain-settled! (fn []
                                                  (when-let [rm @rm-ref]
                                                    (sweep-retired-gen-ns! snapshot gen-ns-state gen-ns-lock active-commits rm)))})
         _ (vreset! rm-ref resource-manager)
         lookup #(registry/binding-value @snapshot %)
         make-resource-ref
         (fn [res-id]
           {:resource-id res-id
            :value (fn [] ((:resource-value resource-manager) res-id))
            :with-resource (fn [f] ((:with-resource resource-manager) res-id f))
            :submit-leased! (fn [f] (resources/submit-leased! resource-manager res-id f))
            :schedule-once-leased! (fn [delay-ms f] (resources/schedule-once-leased! resource-manager res-id delay-ms f))
            :schedule-periodic-leased! (fn [init-ms period-ms f]
                                         (resources/schedule-periodic-leased! resource-manager res-id init-ms period-ms f))})
         app-ctx {:snapshot snapshot
                  :gen-ns-state gen-ns-state
                  :gen-ns-lock gen-ns-lock
                  :active-commits active-commits
                  :resource-manager resource-manager
                  :lookup lookup
                  :config config
                  :budget budget
                  :eval-ctx {:lookup lookup
                             :max-source-bytes max-source-bytes
                             :make-resource-ref make-resource-ref
                             :host-config host-config
                             :gen-ns-state gen-ns-state}}
         detach-plugin-with-report! (fn
                                      ([id] (detach-plugin-with-report!* app-ctx id {}))
                                      ([id opts] (detach-plugin-with-report!* app-ctx id opts)))
         detach-plugin! (fn self
                          ([id] (self id {}))
                          ([id opts]
                           (let [{:keys [retired-handles affected-plugin-ids retired-plugin-ids]}
                                 (detach-plugin-with-report! id opts)]
                             (with-meta {:id id :detached? true}
                               {:cordis/retired-handles retired-handles
                                :cordis/affected-plugin-ids affected-plugin-ids
                                :cordis/retired-plugin-ids retired-plugin-ids}))))]
     {:register-entrypoint (fn
                             ([name base] (edit! app-ctx registry/register nil name base {}) name)
                             ([name base options] (edit! app-ctx registry/register nil name base options) name))
      :entrypoint-value lookup
      :list-entrypoints #(registry/list-entrypoints @snapshot)
      :inspect-entrypoint #(registry/inspect-entrypoint @snapshot %)
      :list-fibers #(registry/list-fibers @snapshot)
      :list-plugins #(list-loaded-plugins @snapshot)
      :list-plugin-entries #(list-plugin-entries @snapshot)
      :inspect-kernel #(:cut @snapshot)
      :load-plugin #(load-plugin* app-ctx %)
      :reload-plugin! (fn
                        ([id] (reload-plugin!* app-ctx id {}))
                        ([id opts] (reload-plugin!* app-ctx id opts)))
      :register-plugin! (fn
                          ([id] (register-plugin!* app-ctx id {}))
                          ([id opts] (register-plugin!* app-ctx id opts)))
      :define-plugin! (fn
                        ([id source-str] (define-plugin!* app-ctx id source-str {}))
                        ([id source-str opts] (define-plugin!* app-ctx id source-str opts)))
      :reload-plugin-source! (fn
                               ([id source-str] (reload-plugin-source!* app-ctx id source-str {}))
                               ([id source-str opts] (reload-plugin-source!* app-ctx id source-str opts)))
      :detach-plugin-with-report! detach-plugin-with-report!
      :detach-plugin! detach-plugin!
      :plugin-checkpoint #(plugin-checkpoint* app-ctx %)
      :plugin-source (fn [id]
                       (let [entry (get-in @snapshot [:plugin-entries id])]
                         (cond
                           (string? (:source entry)) (:source entry)
                           (:path entry)
                           (:source-str (files/read-source-file
                                          (:path entry)
                                          (cond-> {}
                                            (some? max-source-bytes) (assoc :max-source-bytes max-source-bytes))))
                           :else nil)))
      :attach! (fn
                 ([plugin] (attach-at! app-ctx plugin {}))
                 ([plugin target] (attach-at! app-ctx plugin {:override target})))
      :detach! (fn
                 ([handle] (detach-with-report! app-ctx handle {}) nil)
                 ([handle options] (detach-with-report! app-ctx handle options) nil))
      :detach-with-report! (fn
                             ([handle] (detach-with-report! app-ctx handle {}))
                             ([handle options] (detach-with-report! app-ctx handle options)))
      ;; Managed resources, faults, and close lifecycle
      :with-resource (:with-resource resource-manager)
      :resource-value (:resource-value resource-manager)
      :inspect-resources (:inspect-resources resource-manager)
      :faults (:list-faults resource-manager)
      :resolve-fault! (:resolve-fault! resource-manager)
      :close! (fn
                ([] (close-app!* app-ctx {}))
                ([opts] (close-app!* app-ctx opts)))
      :submit-leased! (fn [res-id f] (resources/submit-leased! resource-manager res-id f))
      :schedule-once-leased! (fn [res-id delay-ms f] (resources/schedule-once-leased! resource-manager res-id delay-ms f))
      :schedule-periodic-leased! (fn [res-id init-ms period-ms f]
                                   (resources/schedule-periodic-leased! resource-manager res-id init-ms period-ms f))})))
