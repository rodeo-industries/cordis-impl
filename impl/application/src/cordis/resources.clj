(ns cordis.resources
  "Algebras 2, 3, & 5: Epoch-pinned LeaseGate, incarnation-indexed resource
  reconciler (Branch A atomic Prepare-Publish-Drain & Branch B fenced
  phase-preserving exclusive cutover), CloseApp drain lifecycle, and 4 pure-JDK
  passive built-in resource adapters (zero external dependencies)."
  (:require [clojure.set :as set])
  (:import [java.lang AutoCloseable]
           [java.net.http HttpClient HttpClient$Redirect HttpClient$Version]
           [java.time Duration]
           [java.util.concurrent Callable Delayed Executors ExecutorService Future
            RejectedExecutionException ScheduledExecutorService
            ScheduledFuture ThreadFactory TimeUnit TimeoutException]
           [java.util.concurrent.atomic AtomicBoolean AtomicLong AtomicReference]
           [java.util.concurrent.locks Condition ReentrantLock]))

;; ---- 1. Pure LeaseGate State Machine (mirrors `CordisHost.Drain` 1:1) ----

(def valid-timeout-policies #{:quarantine :force-destroy})
(def valid-overlap-modes #{:overlap-allowed :exclusive})

(defn gate-reserve
  ([incarnation] (gate-reserve incarnation :quarantine))
  ([incarnation timeout-policy]
   {:incarnation incarnation
    :timeout-policy (or timeout-policy :quarantine)
    :phase {:tag :reserved}
    :next-seq 0
    :ext-leases []
    :dep-leases []
    :stop-claims 0}))

(defn gate-live? [phase]
  (boolean (#{:reserved :open :draining :quarantined :stopping :stop-failed :stop-unknown}
            (:tag phase))))

(defn gate-terminal? [phase]
  (boolean (#{:aborted-no-alloc :closed} (:tag phase))))

(defn gate-activate [g]
  (when (= :reserved (:tag (:phase g)))
    (assoc g :phase {:tag :open})))

(defn gate-abort-unused [g]
  (when (and (= :reserved (:tag (:phase g)))
             (empty? (:ext-leases g))
             (empty? (:dep-leases g))
             (zero? (:stop-claims g)))
    (assoc g :phase {:tag :aborted-no-alloc})))

(defn gate-abort-with-partial [g]
  (when (and (= :reserved (:tag (:phase g)))
             (empty? (:ext-leases g))
             (empty? (:dep-leases g))
             (zero? (:stop-claims g)))
    (assoc g :phase {:tag :stopping :forced false} :stop-claims 1)))

(defn- vec-remove-one [xs v]
  (let [n (count xs)]
    (cond
      (zero? n) xs
      (= v (peek xs)) (pop xs)
      :else
      (loop [i (dec n)]
        (cond
          (neg? i) xs
          (= v (nth xs i)) (into (subvec xs 0 i) (subvec xs (inc i)))
          :else (recur (dec i)))))))

(defn gate-acquire-ext [g]
  (when (= :open (:tag (:phase g)))
    (let [s (:next-seq g)]
      [(-> g
           (assoc :next-seq (inc s))
           (update :ext-leases conj s))
       s])))

(defn gate-release-ext [g inc-id s]
  (if (= inc-id (:incarnation g))
    (let [xs (:ext-leases g)
          xs' (vec-remove-one xs s)]
      (if (identical? xs xs') g (assoc g :ext-leases xs')))
    g))

(defn gate-acquire-dep [g dep-inst]
  (when (and (= :open (:tag (:phase g)))
             (not (some #(= % dep-inst) (:dep-leases g))))
    (update g :dep-leases conj dep-inst)))

(defn gate-release-dep [g inc-id dep-inst]
  (if (= inc-id (:incarnation g))
    (let [xs (:dep-leases g)
          xs' (vec-remove-one xs dep-inst)]
      (if (identical? xs xs') g (assoc g :dep-leases xs')))
    g))

(defn gate-begin-drain [g deadline]
  (when (= :open (:tag (:phase g)))
    (assoc g :phase {:tag :draining :deadline deadline})))

(defn gate-claim-normal-stop [g]
  (when (and (#{:draining :quarantined} (:tag (:phase g)))
             (empty? (:ext-leases g))
             (empty? (:dep-leases g))
             (zero? (:stop-claims g)))
    (assoc g :phase {:tag :stopping :forced false} :stop-claims 1)))

(defn gate-trigger-timeout [g now]
  (when (and (= :draining (:tag (:phase g)))
             (>= now (:deadline (:phase g)))
             (or (seq (:ext-leases g)) (seq (:dep-leases g))))
    (if (and (= :force-destroy (:timeout-policy g))
             (empty? (:dep-leases g))
             (zero? (:stop-claims g)))
      (assoc g :phase {:tag :stopping :forced true} :stop-claims 1)
      (assoc g :phase {:tag :quarantined}))))

(defn gate-complete-stop [g outcome]
  (when (and (= :stopping (:tag (:phase g)))
             (= 1 (:stop-claims g)))
    (case (:tag outcome)
      :confirmed (assoc g :phase {:tag :closed})
      :failed (assoc g :phase {:tag :stop-failed :err (:err outcome)})
      :unknown (assoc g :phase {:tag :stop-unknown})
      nil)))

(defn gate-resolve-fault [g evidence]
  (when (and (#{:stop-failed :stop-unknown} (:tag (:phase g)))
             (empty? (:dep-leases g))
             (#{:adapter-confirmed :operator-force-ack} evidence))
    (assoc g :phase {:tag :closed})))

;; ---- 2. Pure Reconciler State Machine (mirrors `CordisHost.Reconcile` 1:1) ----

(def reconcile-empty
  {:current []
   :current-map {}
   :store []
   :ticket-ledger []
   :live-insts (sorted-set)
   :retiring-insts #{}
   :next-inst 0
   :next-ticket 0})

(defn- assoc-lookup [pairs k]
  (some (fn [[pk pv]] (when (= pk k) pv)) pairs))

(defn- assoc-keys [pairs]
  (mapv first pairs))

(defn- indexed-pos [pairs id]
  (let [n (count pairs)]
    (if (and (integer? id) (<= 0 id) (< id n) (= id (first (nth pairs id))))
      (long id)
      (loop [i 0]
        (when (< i n)
          (if (= id (first (nth pairs i)))
            i
            (recur (inc i))))))))

(defn- current-map-of [st]
  (if (contains? st :current-map)
    (:current-map st)
    (into {} (:current st))))

(defn- current-lookup [st id]
  (if (contains? st :current-map)
    (get (:current-map st) id)
    (assoc-lookup (:current st) id)))

(defn- store-lookup [st inst]
  (let [store (:store st)]
    (when-let [idx (indexed-pos store inst)]
      (second (nth store idx)))))

(defn- sync-inst-indices [st inst old-rec rec']
  (let [old-ph (some-> old-rec :gate :phase)
        new-ph (:phase (:gate rec'))
        old-live? (boolean (and old-ph (gate-live? old-ph)))
        new-live? (gate-live? new-ph)
        old-ret? (boolean (and old-rec (= :retiring (:origin old-rec)) (not (gate-terminal? old-ph))))
        new-ret? (and (= :retiring (:origin rec')) (not (gate-terminal? new-ph)))]
    (cond-> st
      (and (contains? st :live-insts) (not= old-live? new-live?))
      (update :live-insts (if new-live? conj disj) inst)
      (and (contains? st :retiring-insts) (not= old-ret? new-ret?))
      (update :retiring-insts (if new-ret? conj disj) inst))))

(defn- store-update-rec [st inst f]
  (let [store (:store st)]
    (if-let [idx (indexed-pos store inst)]
      (let [[_ rec] (nth store idx)
            rec' (f rec)]
        (-> st
            (assoc :store (assoc store idx [inst rec']))
            (sync-inst-indices inst rec rec')))
      st)))

(defn- ticket-lookup [st tid]
  (let [ledger (:ticket-ledger st)]
    (when-let [idx (indexed-pos ledger tid)]
      (second (nth ledger idx)))))

(defn- ticket-update-rec [st tid f]
  (let [ledger (:ticket-ledger st)]
    (if-let [idx (indexed-pos ledger tid)]
      (let [[_ trec] (nth ledger idx)]
        (assoc st :ticket-ledger (assoc ledger idx [tid (f trec)])))
      st)))

(defn- live-store-entries [st]
  (if (contains? st :live-insts)
    (keep (fn [inst]
            (when-let [rec (store-lookup st inst)]
              [inst rec]))
          (:live-insts st))
    (filter (fn [[_ rec]] (gate-live? (:phase (:gate rec)))) (:store st))))

(defn- release-deps-in-state [st owner-inst dep-insts]
  (reduce (fn [s [_ dep-inst]]
            (store-update-rec s dep-inst
              (fn [rec]
                (update rec :gate gate-release-dep (:incarnation (:gate rec)) owner-inst))))
          st
          dep-insts))

(defn- retire-published-rec [rec deadline]
  (if-let [g' (gate-begin-drain (:gate rec) deadline)]
    (assoc rec :origin :retiring :gate g')
    (assoc rec :origin :retiring)))

(defn topo-sort-start
  "Deterministic topological start order (dependencies before dependents),
  preserving exact batch-ready vector ordering."
  [desired-pairs subset]
  (let [deps-map (reduce (fn [m [k v]] (if (contains? m k) m (assoc m k (:dep-set v))))
                         {}
                         desired-pairs)]
    (loop [fuel (count subset)
           remaining (vec subset)
           placed []
           placed-set #{}]
      (if (or (zero? fuel) (empty? remaining))
        (into placed remaining)
        (let [rem-set (set remaining)
              ready (filterv (fn [v]
                               (every? (fn [d]
                                         (or (not (contains? rem-set d))
                                             (contains? placed-set d)))
                                       (get deps-map v [])))
                             remaining)]
          (if (empty? ready)
            (into placed remaining)
            (let [ready-set (set ready)]
              (recur (dec fuel)
                     (filterv #(not (contains? ready-set %)) remaining)
                     (into placed ready)
                     (into placed-set ready-set)))))))))

(defn topo-sort-stop
  "Reverse topological stop order (dependents before dependencies),
  matching `CordisHost.Reconcile.topoSortStop`."
  [captured-deps-fn subset]
  (vec (reverse (topo-sort-start (mapv (fn [id] [id {:dep-set (captured-deps-fn id)}]) subset) subset))))

(defn captured-dep-ids [st id]
  (if-let [inst (current-lookup st id)]
    (if-let [rec (store-lookup st inst)]
      (mapv first (:dep-insts rec))
      [])
    []))

(defn current-spec-of [st id]
  (when-let [inst (current-lookup st id)]
    (when-let [rec (store-lookup st inst)]
      (:spec rec))))

(defn diff-plan
  "Exact reconciliation plan matching `CordisHost.Reconcile.diffPlan`."
  [st desired-pairs]
  (let [cur-ids (assoc-keys (:current st))
        ;; First-occurrence lookup matches assoc-lookup and Reconcile.lean
        desired-map (reduce (fn [m [k v]] (if (contains? m k) m (assoc m k v))) {} desired-pairs)
        direct-aff (filterv (fn [id]
                              (let [d-spec (get desired-map id)
                                    c-spec (current-spec-of st id)]
                                (or (nil? d-spec) (not= d-spec c-spec))))
                            cur-ids)
        captured-deps (into {} (map (fn [id] [id (captured-dep-ids st id)])) cur-ids)
        aff (loop [fuel (count cur-ids) acc direct-aff]
              (if (zero? fuel)
                acc
                (let [acc-set (set acc)
                      added (filterv (fn [id]
                                       (and (not (contains? acc-set id))
                                            (some #(contains? acc-set %) (get captured-deps id))))
                                     cur-ids)]
                  (if (empty? added)
                    acc
                    (recur (dec fuel) (into acc added))))))
        aff-set (set aff)
        to-keep (filterv #(not (contains? aff-set %)) cur-ids)
        keep-set (set to-keep)
        to-stop (topo-sort-stop #(get captured-deps % []) aff)
        start-raw (into [] (comp (map first) (distinct) (remove keep-set)) desired-pairs)
        to-start (topo-sort-start desired-pairs start-raw)
        start-ck-set (into #{}
                           (keep (fn [id]
                                   (when-let [spec (get desired-map id)]
                                     (:conflict-key spec))))
                           start-raw)
        live-entries (vec (live-store-entries st))
        direct-blockers
        (vec (keep (fn [[inst rec]]
                     (when (and (some? (:conflict-key (:spec rec)))
                                (contains? start-ck-set (:conflict-key (:spec rec))))
                       inst))
                   live-entries))
        blocker-closure
        (loop [fuel (count live-entries) acc direct-blockers]
          (if (zero? fuel)
            acc
            (let [acc-set (set acc)
                  added (vec (keep (fn [[inst rec]]
                                     (when (and (not (contains? acc-set inst))
                                                (some (fn [[_ dep-inst]] (contains? acc-set dep-inst))
                                                      (:dep-insts rec)))
                                       inst))
                                   live-entries))]
              (if (empty? added)
                acc
                (recur (dec fuel) (into acc added))))))]
    {:affected aff
     :to-keep to-keep
     :to-stop to-stop
     :to-start to-start
     :direct-blockers direct-blockers
     :blocker-closure blocker-closure
     :branch (if (empty? direct-blockers) :branch-a :branch-b)}))

(defn reserve-inst [st id spec]
  (let [ck (:conflict-key spec)
        conflicts? (and (some? ck)
                        (some (fn [[_ rec]] (= ck (:conflict-key (:spec rec))))
                              (live-store-entries st)))]
    (when-not conflicts?
      (let [inst (:next-inst st)
            rec {:inst inst
                 :id id
                 :spec spec
                 :origin :acquiring
                 :dep-insts []
                 :tickets []
                 :gate (gate-reserve inst (:timeout-policy spec))}]
        [(-> st
             (update :store conj [inst rec])
             (sync-inst-indices inst nil rec)
             (assoc :next-inst (inc inst)))
         inst]))))

(defn bind-dep [st inst dep dep-inst]
  (when (not= inst dep-inst)
    (when-let [rec (store-lookup st inst)]
      (when-let [dep-rec (store-lookup st dep-inst)]
        (when (and (= :acquiring (:origin rec))
                   (= :reserved (:tag (:phase (:gate rec))))
                   (some #(= % dep) (:dep-set (:spec rec)))
                   (not (some #(= % dep) (assoc-keys (:dep-insts rec))))
                   (= dep (:id dep-rec)))
          (when-let [dep-gate' (gate-acquire-dep (:gate dep-rec) inst)]
            (-> st
                (store-update-rec dep-inst #(assoc % :gate dep-gate'))
                (store-update-rec inst #(update % :dep-insts (fn [ds] (into [[dep dep-inst]] ds)))))))))))

(defn acquire-ticket [st inst]
  (when-let [rec (store-lookup st inst)]
    (when (gate-live? (:phase (:gate rec)))
      (let [tid (:next-ticket st)
            trec {:tid tid :owner inst :state {:tag :acquired}}]
        [(-> st
             (store-update-rec inst #(update % :tickets conj tid))
             (update :ticket-ledger conj [tid trec])
             (assoc :next-ticket (inc tid)))
         tid]))))

(defn release-ticket [st inst tid outcome]
  (when-let [rec (store-lookup st inst)]
    (when-let [trec (ticket-lookup st tid)]
      (when (and (= inst (:owner trec))
                 (not= :confirmed-released (:tag (:state trec)))
                 (some #(= % tid) (:tickets rec)))
        (let [st1 (ticket-update-rec st tid #(assoc % :state outcome))]
          (if (= :confirmed-released (:tag outcome))
            (store-update-rec st1 inst #(update % :tickets vec-remove-one tid))
            st1))))))

(defn stage-ready [st inst]
  (when-let [rec (store-lookup st inst)]
    (when (and (= :acquiring (:origin rec))
               (every? (fn [d] (some #(= % d) (assoc-keys (:dep-insts rec))))
                       (:dep-set (:spec rec))))
      (when-let [g' (gate-activate (:gate rec))]
        (store-update-rec st inst #(assoc % :origin :staged :gate g'))))))

(defn abort-unused-and-release-deps [st inst]
  (when-let [rec (store-lookup st inst)]
    (when (empty? (:tickets rec))
      (when-let [g' (gate-abort-unused (:gate rec))]
        (-> st
            (store-update-rec inst #(assoc % :origin :retiring :gate g'))
            (release-deps-in-state inst (:dep-insts rec)))))))

(defn abort-with-partial-inst [st inst]
  (when-let [rec (store-lookup st inst)]
    (when-let [g' (gate-abort-with-partial (:gate rec))]
      (store-update-rec st inst #(assoc % :origin :retiring :gate g')))))

(defn retire-staged [st inst deadline]
  (when-let [rec (store-lookup st inst)]
    (when (= :staged (:origin rec))
      (when-let [g' (gate-begin-drain (:gate rec) deadline)]
        (store-update-rec st inst #(assoc % :origin :retiring :gate g'))))))

(defn- published-inst-set [st]
  (into #{} (map second) (:current st)))

(defn- deps-closed-under? [st current-map current-pairs]
  (every? (fn [[_ inst]]
            (when-let [rec (store-lookup st inst)]
              (every? (fn [[d di]]
                        (and (contains? current-map d)
                             (= (get current-map d) di)))
                      (:dep-insts rec))))
          current-pairs))

(defn publish-commit [st new-current deadline]
  (let [new-current-vec (vec new-current)
        ids (assoc-keys new-current-vec)
        nodup-ids? (= (count ids) (count (distinct ids)))
        new-current-map (when nodup-ids? (into {} new-current-vec))
        all-valid? (and nodup-ids?
                        (every? (fn [[id inst]]
                                  (when-let [rec (store-lookup st inst)]
                                    (and (= id (:id rec))
                                         (= :open (:tag (:phase (:gate rec))))
                                         (boolean (#{:staged :published} (:origin rec))))))
                                new-current-vec)
                        (deps-closed-under? st new-current-map new-current-vec))]
    (when all-valid?
      (let [new-inst-set (set (map second new-current-vec))
            old-published (published-inst-set st)
            st1 (reduce (fn [s inst]
                          (store-update-rec s inst #(assoc % :origin :published)))
                        st
                        (set/difference new-inst-set old-published))
            st2 (reduce (fn [s inst]
                          (store-update-rec s inst #(retire-published-rec % deadline)))
                        st1
                        (set/difference old-published new-inst-set))]
        (assoc st2
               :current new-current-vec
               :current-map new-current-map)))))

(defn withdraw-for-close-or-exclusive [st kept-ids deadline]
  (let [kept-set (set kept-ids)
        kept-current (filterv (fn [[id _]] (contains? kept-set id)) (:current st))
        kept-map (into {} kept-current)]
    (when (deps-closed-under? st kept-map kept-current)
      (let [kept-insts (set (map second kept-current))
            st1 (reduce (fn [s inst]
                          (store-update-rec s inst #(retire-published-rec % deadline)))
                        st
                        (set/difference (published-inst-set st) kept-insts))]
        (assoc st1
               :current kept-current
               :current-map kept-map)))))

(defn confirm-close-and-release-deps [st inst confirmed?]
  (when confirmed?
    (when-let [rec (store-lookup st inst)]
      (when (empty? (:tickets rec))
        (when-let [g' (gate-complete-stop (:gate rec) {:tag :confirmed})]
          (-> st
              (store-update-rec inst #(assoc % :gate g'))
              (release-deps-in-state inst (:dep-insts rec))))))))

(defn resolve-fault-and-release-deps [st inst evidence]
  (when-let [rec (store-lookup st inst)]
    (when (empty? (:tickets rec))
      (when-let [g' (gate-resolve-fault (:gate rec) evidence)]
        (-> st
            (store-update-rec inst #(assoc % :gate g'))
            (release-deps-in-state inst (:dep-insts rec)))))))

(defn gate-step-inst [st inst action]
  (when-let [rec (store-lookup st inst)]
    (let [step-retiring (fn [f]
                          (when (= :retiring (:origin rec))
                            (when-let [g' (f (:gate rec))]
                              (store-update-rec st inst #(assoc % :gate g')))))]
      (case (:tag action)
        :acquire-ext (when-let [[g' _] (gate-acquire-ext (:gate rec))]
                       (store-update-rec st inst #(assoc % :gate g')))
        :release-ext (store-update-rec st inst #(assoc % :gate (gate-release-ext (:gate rec) (:inc action) (:seq action))))
        :claim-normal-stop (step-retiring gate-claim-normal-stop)
        :trigger-timeout (step-retiring #(gate-trigger-timeout % (:now action)))
        :fail-stop (step-retiring #(gate-complete-stop % {:tag :failed :err (:err action)}))
        :unknown-stop (step-retiring #(gate-complete-stop % {:tag :unknown}))
        nil))))

;; ---- 3. 4 Pure-JDK Passive Built-in Resource Adapters ----

(defn- daemon-thread-factory [^String prefix]
  (let [counter (AtomicLong. 0)]
    (reify ThreadFactory
      (newThread [_ r]
        (let [t (Thread. r (str prefix "-" (.incrementAndGet counter)))]
          (.setDaemon t true)
          t)))))

(defn- jvm-feature-version []
  (.feature (Runtime/version)))

(defn make-state-cell-adapter []
  {:adapter-version 1
   :validate-config (fn [cfg]
                      (when-not (or (nil? cfg) (map? cfg))
                        (throw (ex-info "Expected a map config for :state-cell" {:config cfg}))))
   :start (fn [{:keys [config]}]
            (let [init-val (cond
                             (fn? (:init-fn config)) ((:init-fn config))
                             (contains? config :init) (:init config)
                             :else {})
                  cell (atom init-val)]
              {:handle cell
               :close-event (:close-event config)
               :close-notify-key (:close-notify-key config)}))
   :stop (fn [{:keys [handle close-event close-notify-key]} _ctx]
           (when (and close-event close-notify-key)
             (let [snap @handle
                   subs (get snap close-notify-key)]
               (when (map? subs)
                 (doseq [[_ sub] subs]
                   (let [sub-fn (cond
                                  (and (map? sub) (ifn? (:on-event sub))) (:on-event sub)
                                  (and (not (map? sub)) (ifn? sub)) sub
                                  :else nil)]
                     (when sub-fn
                       (try (sub-fn close-event) (catch Throwable _ nil))))))))
           (reset! handle nil)
           {:confirmed? true})})

(defn- valid-nonneg-finite-number? [v]
  (cond
    (instance? Long v) (>= (.longValue ^Long v) 0)
    (instance? Integer v) (>= (.intValue ^Integer v) 0)
    (instance? Double v) (let [d (.doubleValue ^Double v)] (and (Double/isFinite d) (>= d 0.0)))
    (instance? Float v) (let [d (.doubleValue ^Float v)] (and (Double/isFinite d) (>= d 0.0)))
    (instance? java.math.BigDecimal v)
    (and (>= (.signum ^java.math.BigDecimal v) 0)
         (Double/isFinite (.doubleValue ^java.math.BigDecimal v)))
    (instance? java.math.BigInteger v)
    (and (>= (.signum ^java.math.BigInteger v) 0)
         (Double/isFinite (.doubleValue ^java.math.BigInteger v)))
    (instance? clojure.lang.BigInt v)
    (and (not (.startsWith (.toString ^Object v) "-"))
         (Double/isFinite (.doubleValue ^Number v)))
    (instance? clojure.lang.Ratio v)
    (and (>= (.signum (.-numerator ^clojure.lang.Ratio v)) 0)
         (Double/isFinite (.doubleValue ^Number v)))
    (number? v)
    (let [d (.doubleValue ^Number v)] (and (Double/isFinite d) (>= d 0.0)))
    :else false))

(defn- validate-pool-config [kind cfg]
  (when-not (or (nil? cfg) (map? cfg))
    (throw (ex-info (str "Expected a map config for " kind) {:config cfg})))
  (when (and (some? (:threads cfg)) (not (pos-int? (:threads cfg))))
    (throw (ex-info (str "Expected positive integer :threads for " kind) {:config cfg})))
  (when (and (contains? cfg :stop-timeout-ms)
             (not (valid-nonneg-finite-number? (:stop-timeout-ms cfg))))
    (throw (ex-info (str "Expected non-negative finite number :stop-timeout-ms for " kind)
                    {:reason :invalid-resource-spec :config cfg}))))

(defn- stop-executor-pool!
  [^ExecutorService pool stop-timeout-ms forced? label on-force!]
  (let [timeout-ms (long stop-timeout-ms)]
    (if forced?
      (do (when on-force! (on-force!))
          (.shutdownNow pool))
      (.shutdown pool))
    (let [terminated? (or (.awaitTermination pool (max 1 timeout-ms) TimeUnit/MILLISECONDS)
                          (do (when on-force! (on-force!))
                              (.shutdownNow pool)
                              (.awaitTermination pool (max 500 (long (quot timeout-ms 2))) TimeUnit/MILLISECONDS)))]
      (if terminated?
        {:confirmed? true}
        {:confirmed? false :error (str label " did not terminate within timeout")}))))

(defn- coerce-stop-timeout-ms ^long [config]
  (let [v (:stop-timeout-ms config)]
    (if (some? v)
      (max 1 (if (>= (double v) (double Long/MAX_VALUE)) Long/MAX_VALUE (long v)))
      5000)))

(defn make-executor-adapter []
  {:adapter-version 1
   :start-atomic? true
   :validate-config #(validate-pool-config :executor %)
   :start (fn [{:keys [id config]}]
            ;; Compute all options BEFORE constructing the ExecutorService so no pool can leak on config error.
            (let [prefix (or (:name-prefix config) (str "cordis-exec-" (name id)))
                  stop-ms (coerce-stop-timeout-ms config)
                  threads (when (:threads config) (int (:threads config)))
                  tf (daemon-thread-factory prefix)
                  ^ExecutorService pool
                  (cond
                    (:cached? config) (Executors/newCachedThreadPool tf)
                    threads (Executors/newFixedThreadPool (int threads) tf)
                    :else (Executors/newSingleThreadExecutor tf))
                  tracked (atom {})
                  reg-lock (Object.)
                  closed-flag (AtomicBoolean. false)]
              {:handle {:executor pool
                        :tracked tracked
                        :reg-lock reg-lock
                        :closed-flag closed-flag
                        :stop-timeout-ms stop-ms}
               :pool pool
               :tracked tracked
               :reg-lock reg-lock
               :closed-flag closed-flag
               :stop-timeout-ms stop-ms}))
   :stop (fn [{:keys [^ExecutorService pool tracked reg-lock ^AtomicBoolean closed-flag stop-timeout-ms]}
              {:keys [forced?]}]
           (let [cancel-tracked!
                 (fn []
                   (let [remaining (locking reg-lock
                                     (.set closed-flag true)
                                     (let [m @tracked]
                                       (reset! tracked {})
                                       m))]
                     (doseq [[_ on-cancel!] remaining]
                       (try (on-cancel!) (catch Throwable _ nil)))))]
             (locking reg-lock
               (.set closed-flag true))
             (stop-executor-pool! pool (long stop-timeout-ms) forced? "ExecutorService" cancel-tracked!)))})

(defn make-scheduler-adapter []
  {:adapter-version 1
   :start-atomic? true
   :validate-config #(validate-pool-config :scheduler %)
   :start (fn [{:keys [id config]}]
            ;; Compute all options BEFORE constructing the ScheduledExecutorService.
            (let [prefix (or (:name-prefix config) (str "cordis-sched-" (name id)))
                  threads (int (or (:threads config) 1))
                  stop-ms (coerce-stop-timeout-ms config)
                  tf (daemon-thread-factory prefix)
                  ^ScheduledExecutorService sched (Executors/newScheduledThreadPool threads tf)
                  tracked (atom #{})
                  reg-lock (Object.)
                  closed-flag (AtomicBoolean. false)]
              {:handle {:scheduler sched
                        :tracked tracked
                        :reg-lock reg-lock
                        :closed-flag closed-flag}
               :scheduler sched
               :tracked tracked
               :reg-lock reg-lock
               :closed-flag closed-flag
               :stop-timeout-ms stop-ms}))
   :stop (fn [{:keys [^ScheduledExecutorService scheduler tracked reg-lock ^AtomicBoolean closed-flag stop-timeout-ms]}
              {:keys [forced?]}]
           (let [futures-to-cancel (locking reg-lock
                                     (.set closed-flag true)
                                     (let [fs @tracked]
                                       (reset! tracked #{})
                                       fs))]
             (doseq [entry futures-to-cancel]
               (let [^ScheduledFuture f (if (map? entry) (:future entry) entry)
                     on-cancel! (when (map? entry) (:on-cancel! entry))]
                 (try (.cancel f (boolean forced?)) (catch Throwable _ nil))
                 (when (ifn? on-cancel!)
                   (try (on-cancel!) (catch Throwable _ nil)))))
             (stop-executor-pool! scheduler (long stop-timeout-ms) forced? "ScheduledExecutorService" nil)))})

(defn make-http-client-adapter
  "Pure-JDK HttpClient adapter enforcing the deterministic JDK 21+ AutoCloseable
  policy from §6: confirms AutoCloseable.close() on JDK 21+, and deterministically
  rejects start on JDK < 21 with {:reason :unsupported-jdk-http-client-close}."
  ([] (make-http-client-adapter jvm-feature-version))
  ([jdk-version-fn]
   {:adapter-version 1
    :validate-config (fn [cfg]
                       (when-not (or (nil? cfg) (map? cfg))
                         (throw (ex-info "Expected a map config for :http-client" {:config cfg}))))
    :start (fn [{:keys [config]}]
             (let [ver (long (jdk-version-fn))]
               (when (< ver 21)
                 (throw (ex-info (str "Managed :http-client requires JDK 21+ for confirmed AutoCloseable.close() (detected JDK " ver ")")
                                 {:reason :unsupported-jdk-http-client-close
                                  :jdk-version ver
                                  :cordis/zero-allocation? true})))
               (let [builder (HttpClient/newBuilder)]
                 (when-let [ms (:connect-timeout-ms config)]
                   (.connectTimeout builder (Duration/ofMillis (long ms))))
                 (when-let [redir (:follow-redirects config)]
                   (.followRedirects builder
                     (case redir
                       :always HttpClient$Redirect/ALWAYS
                       :never HttpClient$Redirect/NEVER
                       HttpClient$Redirect/NORMAL)))
                 (when-let [v (:version config)]
                   (.version builder
                     (case v
                       :http-1-1 HttpClient$Version/HTTP_1_1
                       HttpClient$Version/HTTP_2)))
                 (let [client (.build builder)]
                   (when-not (instance? AutoCloseable client)
                     (throw (ex-info "HttpClient instance does not implement AutoCloseable"
                                     {:reason :unsupported-jdk-http-client-close :jdk-version ver})))
                   {:handle client :client client}))))
    :stop (fn [{:keys [client]} _ctx]
            (if (instance? AutoCloseable client)
              (do (.close ^AutoCloseable client)
                  {:confirmed? true})
              {:confirmed? false :error "HttpClient is not AutoCloseable"}))}))

(defn builtin-adapters []
  {:state-cell (make-state-cell-adapter)
   :executor (make-executor-adapter)
   :scheduler (make-scheduler-adapter)
   :http-client (make-http-client-adapter)})

;; ---- 4. Async Leased Handoff Helpers (4-State Handoff + Linearized Periodic Reg) ----

(defn- wrap-scheduled-future
  ^ScheduledFuture [^ScheduledFuture raw-sf ^AtomicReference state-ref on-cancel!]
  (reify ScheduledFuture
    (cancel [_ may-interrupt?]
      (let [cancelled? (.cancel raw-sf (boolean may-interrupt?))]
        (on-cancel! cancelled?)
        cancelled?))
    (isCancelled [_]
      (or (and state-ref (= :cancelled (.get state-ref)))
          (.isCancelled raw-sf)))
    (isDone [_]
      (or (and state-ref (contains? #{:done :cancelled} (.get state-ref)))
          (.isDone raw-sf)))
    (get [_] (.get raw-sf))
    (get [_ timeout unit] (.get raw-sf timeout unit))
    (getDelay [_ unit] (.getDelay raw-sf unit))
    (compareTo [this other]
      (if (identical? this other) 0 (.compareTo raw-sf ^Delayed other)))))

(defn- extract-scheduler-handle! [res-id leased]
  (let [{:keys [handle release!]} leased]
    (when-not (and (map? handle)
                   (instance? ScheduledExecutorService (:scheduler handle))
                   (:tracked handle)
                   (:reg-lock handle)
                   (:closed-flag handle))
      (release!)
      (throw (ex-info (str "Resource " res-id " is not a managed scheduler")
                      {:reason :invalid-resource-type :resource-id res-id})))
    handle))

(defn- run-one-shot-leased!
  "Shared 4-state one-shot leased handoff (`:queued -> :running -> :done` or
  `:queued -> :cancelled`). Exactly one terminal transition releases the lease."
  [res-id release! reg-lock tracked ^AtomicBoolean closed-flag untrack-fn! submit-fn! wrap-fn]
  (let [state-ref (AtomicReference. :queued)
        entry-box (atom nil)
        completed? (atom false)
        release-once! (fn []
                        (try
                          (when (and reg-lock tracked)
                            (locking reg-lock
                              (reset! completed? true)
                              (when-let [e @entry-box]
                                (untrack-fn! tracked e))))
                          (finally
                            (release!))))
        cancel-if-queued! (fn []
                            (when (.compareAndSet state-ref :queued :cancelled)
                              (when-let [e @entry-box]
                                (when (instance? Future e)
                                  (try (.cancel ^Future e false) (catch Throwable _ nil))))
                              (release-once!)
                              true))
        run-body! (fn [f]
                    (if (.compareAndSet state-ref :queued :running)
                      (try
                        (f)
                        (finally
                          (.set state-ref :done)
                          (release-once!)))
                      nil))]
    (try
      (let [[raw-fut entry]
            (if (and reg-lock tracked closed-flag)
              (locking reg-lock
                (when (.get closed-flag)
                  (throw (ex-info "Resource is closing" {:reason :resource-closed :resource-id res-id})))
                (let [[rf e track-fn!] (submit-fn! run-body! cancel-if-queued!)]
                  (when-not @completed?
                    (reset! entry-box e)
                    (track-fn! tracked e))
                  [rf e]))
              (let [[rf e _] (submit-fn! run-body! cancel-if-queued!)]
                (reset! entry-box e)
                [rf e]))]
        (wrap-fn raw-fut state-ref cancel-if-queued!))
      (catch Throwable cause
        (cancel-if-queued!)
        (throw cause)))))

(defn- acquire-open-resource! [manager res-id msg]
  (or ((:acquire-single! manager) res-id)
      (throw (ex-info msg {:reason :resource-unavailable :resource-id res-id}))))

(defn submit-leased!
  "4-state leased handoff for a managed :executor resource with atomic
  `:queued -> :running -> :done` / `:queued -> :cancelled` state tracking."
  [manager res-id f]
  (let [{:keys [handle release!]} (acquire-open-resource! manager res-id (str "Resource " res-id " is not open for leased submission"))
        ^ExecutorService pool
        (cond
          (instance? ExecutorService handle) handle
          (and (map? handle) (instance? ExecutorService (:executor handle))) (:executor handle)
          :else (do (release!)
                    (throw (ex-info (str "Resource " res-id " is not a managed executor")
                                    {:reason :invalid-resource-type :resource-id res-id}))))
        tracked (when (map? handle) (:tracked handle))
        reg-lock (when (map? handle) (:reg-lock handle))
        ^AtomicBoolean closed-flag (when (map? handle) (:closed-flag handle))]
    (run-one-shot-leased!
      res-id release! reg-lock tracked closed-flag
      (fn [tr rf] (swap! tr dissoc rf))
      (fn [run-body! cancel-if-queued!]
        (let [^Future rf (.submit pool ^Callable (fn [] (run-body! f)))]
          [rf rf (fn [tr k] (swap! tr assoc k cancel-if-queued!))]))
      (fn [^Future raw-fut ^AtomicReference state-ref cancel-if-queued!]
        (reify Future
          (cancel [_ may-interrupt?]
            (let [cancelled? (.cancel raw-fut (boolean may-interrupt?))]
              (when cancelled? (cancel-if-queued!))
              cancelled?))
          (isCancelled [_]
            (or (= :cancelled (.get state-ref)) (.isCancelled raw-fut)))
          (isDone [_]
            (or (contains? #{:done :cancelled} (.get state-ref)) (.isDone raw-fut)))
          (get [_] (.get raw-fut))
          (get [_ timeout unit] (.get raw-fut timeout unit)))))))

(defn schedule-once-leased!
  "4-state leased handoff for a one-shot delayed task on a managed :scheduler
  with atomic `:queued -> :running -> :done` / `:queued -> :cancelled` tracking."
  [manager res-id delay-ms f]
  (let [leased (acquire-open-resource! manager res-id (str "Scheduler resource " res-id " is not open"))
        {:keys [^ScheduledExecutorService scheduler tracked reg-lock ^AtomicBoolean closed-flag]}
        (extract-scheduler-handle! res-id leased)]
    (run-one-shot-leased!
      res-id (:release! leased) reg-lock tracked closed-flag
      (fn [tr e] (swap! tr disj e))
      (fn [run-body! cancel-if-queued!]
        (let [^ScheduledFuture sf (.schedule scheduler ^Runnable (fn [] (run-body! f))
                                             (long delay-ms) TimeUnit/MILLISECONDS)
              entry {:future sf :on-cancel! cancel-if-queued!}]
          [sf entry (fn [tr e] (swap! tr conj e))]))
      (fn [^ScheduledFuture raw-sf ^AtomicReference state-ref cancel-if-queued!]
        (let [^ScheduledFuture wrapped-sf
              (wrap-scheduled-future raw-sf state-ref
                                     (fn [cancelled?] (when cancelled? (cancel-if-queued!))))]
          {:future wrapped-sf
           :cancel! (fn [may-interrupt?] (.cancel wrapped-sf (boolean may-interrupt?)))})))))

(defn schedule-periodic-leased!
  "Linearized periodic registration on a managed :scheduler: registers the
  ScheduledFuture under the scheduler's drain-synchronized lock (rejecting if
  draining/closing) and acquires/releases a per-tick external lease on each tick."
  [manager res-id initial-delay-ms period-ms f]
  (let [leased (acquire-open-resource! manager res-id (str "Scheduler resource " res-id " is not open"))
        {:keys [^ScheduledExecutorService scheduler tracked reg-lock ^AtomicBoolean closed-flag]}
        (extract-scheduler-handle! res-id leased)
        {:keys [inc-id release!]} leased
        cancelled-flag (AtomicBoolean. false)
        terminated-flag (AtomicBoolean. false)
        entry-box (atom nil)
        untrack-only! (fn []
                        (locking reg-lock
                          (when-let [e @entry-box]
                            (swap! tracked disj e))))
        untrack! (fn []
                   (when (.compareAndSet cancelled-flag false true)
                     (untrack-only!)))]
    (try
      (let [^ScheduledFuture raw-sf
            (locking reg-lock
              (when (.get closed-flag)
                (throw (ex-info "Scheduler is closing" {:reason :resource-closed :resource-id res-id})))
              (let [f-fut (.scheduleWithFixedDelay scheduler
                            ^Runnable
                            (fn []
                              (when-not (.get cancelled-flag)
                                (when-let [tick-lease ((:acquire-inc! manager) inc-id)]
                                  (try
                                    (when-not (.get cancelled-flag) (f))
                                    (catch Exception e
                                      (binding [*out* *err*]
                                        (println "Warning: periodic leased task on" res-id "threw:"
                                                 (or (ex-message e) (.getSimpleName (class e))))))
                                    (catch Throwable t
                                      (.set terminated-flag true)
                                      (untrack-only!)
                                      (throw t))
                                    (finally ((:release! tick-lease)))))))
                            (long initial-delay-ms)
                            (long period-ms)
                            TimeUnit/MILLISECONDS)
                    entry {:future f-fut :on-cancel! untrack!}]
                (when-not (.get terminated-flag)
                  (reset! entry-box entry)
                  (swap! tracked conj entry))
                f-fut))
            ^ScheduledFuture wrapped-sf
            (wrap-scheduled-future raw-sf nil
                                   (fn [cancelled?]
                                     (if cancelled? (untrack!) (untrack-only!))))]
        (release!)
        {:future wrapped-sf
         :cancel! (fn [may-interrupt?] (.cancel wrapped-sf (boolean may-interrupt?)))})
      (catch Throwable cause
        (try (untrack!) (finally (release!)))
        (throw cause)))))

;; ---- 6. Live Host Resource Manager & Coordinator (Algebra 3 + Algebra 5) ----

(defn- validate-timeout-ms! ^long [v label]
  (when-not (valid-nonneg-finite-number? v)
    (throw (ex-info (str "Expected non-negative finite timeout for " label)
                    {:reason :invalid-timeout :label label :value v})))
  (if (>= (double v) (double Long/MAX_VALUE))
    Long/MAX_VALUE
    (long v)))

(defn validate-spec-map!
  "Validate SpecMapWF for a desired resource map {res-id -> spec}:
  every spec has valid adapter, valid config, valid overlap/timeout-policy,
  every dep is in dom(D), and the dependency graph is strictly acyclic."
  [desired-map adapters]
  (doseq [[res-id spec] desired-map]
    (when-not (keyword? res-id)
      (throw (ex-info "Resource ID must be a keyword" {:reason :invalid-resource-spec :resource-id res-id})))
    (when-not (map? spec)
      (throw (ex-info "Resource spec must be a map" {:reason :invalid-resource-spec :resource-id res-id})))
    (let [adapter-id (:adapter spec)
          adapter (get adapters adapter-id)
          overlap (or (:overlap spec) :overlap-allowed)
          tp (or (:timeout-policy spec) :quarantine)
          deps (or (:depends-on spec) [])]
      (when-not adapter
        (throw (ex-info (str "Unknown resource adapter: " adapter-id)
                        {:reason :unknown-adapter :resource-id res-id :adapter adapter-id})))
      (when-not (contains? valid-overlap-modes overlap)
        (throw (ex-info (str "Invalid :overlap mode: " overlap)
                        {:reason :invalid-resource-spec :resource-id res-id :overlap overlap})))
      (when (and (= overlap :exclusive) (nil? (:conflict-key spec)))
        (throw (ex-info "Exclusive resource must declare a non-nil :conflict-key"
                        {:reason :invalid-resource-spec :resource-id res-id})))
      (when-not (contains? valid-timeout-policies tp)
        (throw (ex-info (str "Invalid :timeout-policy: " tp)
                        {:reason :invalid-resource-spec :resource-id res-id :timeout-policy tp})))
      (when-not (and (coll? deps) (every? keyword? deps))
        (throw (ex-info "Expected :depends-on to be a collection of resource keywords"
                        {:reason :invalid-resource-spec :resource-id res-id :depends-on deps})))
      (doseq [d deps]
        (when-not (contains? desired-map d)
          (throw (ex-info (str "Resource " res-id " depends on undeclared resource " d)
                          {:reason :missing-resource-dependency :resource-id res-id :dependency d}))))
      (when (some? (:drain-timeout-ms spec))
        (validate-timeout-ms! (:drain-timeout-ms spec) :drain-timeout-ms))
      (when-let [vf (:validate-config adapter)]
        (vf (:config spec)))))
  ;; Unique :conflict-key across distinct :exclusive resources in desired-map
  (reduce (fn [seen [res-id spec]]
            (if (= :exclusive (or (:overlap spec) :overlap-allowed))
              (let [ck (:conflict-key spec)]
                (if-let [other (get seen ck)]
                  (throw (ex-info (str "Duplicate exclusive :conflict-key " ck " declared by " other " and " res-id)
                                  {:reason :duplicate-conflict-key
                                   :conflict-key ck
                                   :resource-ids [other res-id]}))
                  (assoc seen ck res-id)))
              seen))
          {}
          (sort-by key desired-map))
  ;; Cycle check via DFS
  (letfn [(dfs [id visiting visited]
            (cond
              (contains? visiting id)
              (throw (ex-info (str "Cyclic resource dependency involving " id)
                              {:reason :cyclic-resource-dependency :resource-id id}))
              (contains? visited id) visited
              :else
              (let [visiting' (conj visiting id)
                    deps (or (:depends-on (get desired-map id)) [])
                    visited' (reduce (fn [vis d] (dfs d visiting' vis)) visited deps)]
                (conj visited' id))))]
    (reduce (fn [vis id] (dfs id #{} vis)) #{} (sort (keys desired-map))))
  true)

(defn normalize-effective-spec
  ([res-id raw-spec adapters]
   (normalize-effective-spec res-id raw-spec adapters 5000))
  ([res-id raw-spec adapters default-drain-ms]
   (let [adapter-id (:adapter raw-spec)
         adapter (get adapters adapter-id)
         overlap (or (:overlap raw-spec) :overlap-allowed)]
     {:owner (or (:owner raw-spec) :host)
      :adapter adapter-id
      :adapter-version (long (or (:adapter-version adapter) 1))
      :callback-version (long (or (:callback-version raw-spec) 1))
      :config (or (:config raw-spec) {})
      :dep-set (vec (distinct (or (:depends-on raw-spec) [])))
      :overlap overlap
      :conflict-key (when (= overlap :exclusive)
                      (if (some? (:conflict-key raw-spec)) (:conflict-key raw-spec) [res-id]))
      :timeout-policy (or (:timeout-policy raw-spec) :quarantine)
      :drain-timeout-ms (validate-timeout-ms! (if (some? (:drain-timeout-ms raw-spec))
                                                (:drain-timeout-ms raw-spec)
                                                (or default-drain-ms 5000))
                                              :drain-timeout-ms)})))

(defmacro ^:private with-lock [lock & body]
  `(let [^ReentrantLock l# ~lock]
     (.lock l#)
     (try ~@body (finally (.unlock l#)))))

(def ^:private mono-origin-ns (System/nanoTime))

(defn- now-ms ^long []
  (quot (unchecked-subtract (System/nanoTime) (long mono-origin-ns)) 1000000))

(defn- saturating-add-ms ^long [^long base ^long delta]
  (cond
    (<= delta 0) base
    (> delta (- Long/MAX_VALUE base)) Long/MAX_VALUE
    :else (+ base delta)))

(defn- safe-nonneg-long ^long [v fallback]
  (if (valid-nonneg-finite-number? v)
    (if (>= (double v) (double Long/MAX_VALUE)) Long/MAX_VALUE (long v))
    (long fallback)))

(defn- saturating-stop-bound-ms ^long [spec default-drain-ms]
  (let [spec-drain (safe-nonneg-long (:drain-timeout-ms spec) default-drain-ms)
        cfg-stop (safe-nonneg-long (:stop-timeout-ms (:config spec)) 0)
        d3 (if (> spec-drain (quot Long/MAX_VALUE 3)) Long/MAX_VALUE (* 3 spec-drain))
        s-plus (saturating-add-ms cfg-stop 1500)]
    (max 1500 (max d3 s-plus))))

(defn- err-msg-of [^Throwable t]
  (or (ex-message t) (.getSimpleName (class t))))

(defn- release-all-tickets [r inst rec]
  (reduce (fn [acc tid] (or (release-ticket acc inst tid {:tag :confirmed-released}) acc))
          r
          (:tickets rec)))

(defn- prune-terminal-config [r inst]
  (if-let [rec (store-lookup r inst)]
    (if (gate-terminal? (:phase (:gate rec)))
      (store-update-rec r inst #(assoc-in % [:spec :config] nil))
      r)
    r))

(defn has-retiring-incarnations?
  "Return true iff any incarnation in `rm-state` is currently `:retiring` and
  has not yet reached a terminal gate phase."
  [rm-state]
  (let [r (:reconcile rm-state)]
    (if (contains? r :retiring-insts)
      (boolean (seq (:retiring-insts r)))
      (boolean
        (some (fn [[_ rec]]
                (and (= :retiring (:origin rec))
                     (not (gate-terminal? (:phase (:gate rec))))))
              (:store r))))))

(defn- admitting-open? [st]
  (and (= :open (:app-phase st)) (not (:close-pending st))))

(defn- non-open-phase [st]
  (let [phase (:app-phase st)]
    (if (= :open phase) :close-pending phase)))

(defn- find-record [st inst]
  (store-lookup (:reconcile st) inst))

(defn- assert-tx-fence-locked! [st tx-id msg]
  (let [tx (:active-tx st)]
    (when-not (and tx
                   (= tx-id (:tx-id tx))
                   (= (:expected-rev tx) (:revision st))
                   (= :open (:app-phase st)))
      (throw (ex-info msg {:reason :tx-fenced :tx-id tx-id :app-phase (:app-phase st)})))))

(defn- verify-edit-phase-locked! [st]
  (when-not (admitting-open? st)
    (let [eff-phase (non-open-phase st)]
      (throw (ex-info (str "Application is not open for edits (phase: " eff-phase ")")
                      {:reason :app-closing
                       :app-phase eff-phase})))))

(defn- settled-snapshot? [{:keys [leases stops retiring?]}]
  (and (zero? (long leases))
       (zero? (long stops))
       (not retiring?)))

(defn- swap-state-locked!
  "Update manager state under `lock` and publish the matching `:retiring?` flag
  into the lock-free `settlement` snapshot atom with strict visibility ordering:
  `:retiring? true` is published BEFORE exposing `st'`, and in `finally`
  `:retiring?` is always re-synchronized from the CURRENT `@state` so neither
  reentrant state watches nor throwing watches can leave `settlement` stale.
  Returns the resulting settlement snapshot."
  [{:keys [state settlement]} f]
  (let [st' (f @state)
        ret? (has-retiring-incarnations? st')]
    (when ret?
      (swap! settlement assoc :retiring? true))
    (try
      (reset! state st')
      (finally
        (swap! settlement assoc :retiring? (has-retiring-incarnations? @state))))
    @settlement))

(defn- rm-settled? [{:keys [settlement]}]
  ;; Single lock-free atomic snapshot read (gen-ns-lock never acquires rm.lock).
  (settled-snapshot? @settlement))

(defn- notify-if-settled! [{:keys [on-drain-settled!]} settled?]
  (when (and settled? (ifn? on-drain-settled!))
    (try (on-drain-settled!) (catch Throwable _ nil))))

(defn- maybe-shutdown-executors-locked!
  [{:keys [state fault-resolving ^ExecutorService retire-exec ^ExecutorService stop-exec]}]
  (let [st @state]
    (when (and (= :closed (:app-phase st))
               (not (has-retiring-incarnations? st))
               (empty? @fault-resolving))
      (try (.shutdown retire-exec) (catch Throwable _ nil))
      (try (.shutdown stop-exec) (catch Throwable _ nil)))))

(defn- release-driver-under-lock! [{:keys [active-drivers] :as rm} inst token]
  (when (identical? token (get @active-drivers inst))
    (vswap! active-drivers dissoc inst))
  (maybe-shutdown-executors-locked! rm))

(defn- release-driver-locked! [{:keys [lock] :as rm} inst token]
  (with-lock lock (release-driver-under-lock! rm inst token)))

(declare schedule-drain-driver!)

(defn- drive-incarnation-stop!
  [{:keys [lock ^Condition drain-cond state settlement default-drain-ms
           ^ExecutorService stop-exec] :as rm}
   inst]
  (let [claimed? (volatile! false)
        claimed-rec (volatile! nil)
        outcome-installed? (volatile! false)
        interrupted? (volatile! false)]
    (try
      (let [claim-res
            (with-lock lock
              (let [st @state
                    rec (find-record st inst)]
                (when (and rec (= :retiring (:origin rec)))
                  (let [g (:gate rec)
                        ph (:phase g)
                        now (now-ms)]
                    (or
                      (when-let [r' (gate-step-inst (:reconcile st) inst {:tag :claim-normal-stop})]
                        (vreset! claimed? true)
                        (vreset! claimed-rec rec)
                        (swap-state-locked! rm #(assoc % :reconcile r'))
                        {:claimed? true :forced? false :rec rec})
                      (when (and (= :draining (:tag ph)) (>= now (:deadline ph)))
                        (when-let [r' (gate-step-inst (:reconcile st) inst {:tag :trigger-timeout :now now})]
                          (let [rec' (store-lookup r' inst)
                                stopping? (= :stopping (:tag (:phase (:gate rec'))))]
                            (when stopping?
                              (vreset! claimed? true)
                              (vreset! claimed-rec rec'))
                            (swap-state-locked! rm #(assoc % :reconcile r'))
                            (if stopping?
                              {:claimed? true :forced? true :rec rec'}
                              {:quarantined? true :rec rec'})))))))))]
        (when (:claimed? claim-res)
          (let [{:keys [forced? rec]} claim-res
                hinfo (get (:handles @state) inst)
                adapter (:adapter hinfo)
                stop-result
                (try
                  (let [stop-bound-ms (saturating-stop-bound-ms (:spec rec) default-drain-ms)]
                    (if (and adapter (:stop adapter) (:adapter-ctx hinfo))
                      (let [stop-state (AtomicReference. :queued)
                            release-stop-count!
                            (fn []
                              (let [snap (swap! settlement update :stops dec)]
                                (when (settled-snapshot? snap)
                                  (notify-if-settled! rm true))))
                            ^Future fut
                            (do
                              (swap! settlement update :stops inc)
                              (try
                                (.submit stop-exec
                                  ^Callable
                                  (fn []
                                    (when (.compareAndSet stop-state :queued :running)
                                      (try
                                        ((:stop adapter) (:adapter-ctx hinfo) {:forced? forced? :inst inst :id (:id rec)})
                                        (catch Throwable cause
                                          {:confirmed? false :error (err-msg-of cause) :cause cause})
                                        (finally
                                          (.set stop-state :done)
                                          (release-stop-count!))))))
                                (catch Throwable submit-err
                                  (when (.compareAndSet stop-state :queued :cancelled)
                                    (release-stop-count!))
                                  (throw submit-err))))]
                        (try
                          (.get fut stop-bound-ms TimeUnit/MILLISECONDS)
                          (catch TimeoutException _
                            (.cancel fut true)
                            (when (.compareAndSet stop-state :queued :cancelled)
                              (release-stop-count!))
                            {:unknown? true :error "Adapter stop timed out"})
                          (catch InterruptedException _
                            (.cancel fut true)
                            (when (.compareAndSet stop-state :queued :cancelled)
                              (release-stop-count!))
                            (vreset! interrupted? true)
                            {:unknown? true :error "Adapter stop wait interrupted"})))
                      {:confirmed? true}))
                  (catch Throwable cause
                    {:confirmed? false :error (err-msg-of cause) :cause cause}))
                settled?
                (with-lock lock
                  (let [cur-rec (:reconcile @state)
                        snap
                        (cond
                          (:confirmed? stop-result)
                          (let [cur-rec2 (release-all-tickets cur-rec inst (store-lookup cur-rec inst))]
                            (if-let [r' (confirm-close-and-release-deps cur-rec2 inst true)]
                              (swap-state-locked!
                                rm
                                (fn [s] (-> s
                                            (assoc :reconcile (prune-terminal-config r' inst))
                                            (update :handles dissoc inst))))
                              @settlement))

                          (:unknown? stop-result)
                          (if-let [r' (gate-step-inst cur-rec inst {:tag :unknown-stop})]
                            (swap-state-locked! rm #(assoc % :reconcile r'))
                            @settlement)

                          :else
                          (let [err-msg (or (:error stop-result) "Adapter stop failed")]
                            (if-let [r' (gate-step-inst cur-rec inst {:tag :fail-stop :err err-msg})]
                              (swap-state-locked! rm #(assoc % :reconcile r'))
                              @settlement)))]
                    (vreset! outcome-installed? true)
                    (.signalAll drain-cond)
                    (maybe-shutdown-executors-locked! rm)
                    (and (:confirmed? stop-result) (settled-snapshot? snap))))]
            (notify-if-settled! rm settled?)
            (doseq [[_ dep-inst] (:dep-insts rec)]
              (schedule-drain-driver! rm dep-inst))))
        claim-res)
      (finally
        (when (and @claimed? (not @outcome-installed?))
          (let [settled-now?
                (try
                  (with-lock lock
                    (let [cur-rec (:reconcile @state)]
                      (when (= :stopping (some-> (store-lookup cur-rec inst) :gate :phase :tag))
                        (when-let [r' (gate-step-inst cur-rec inst {:tag :unknown-stop})]
                          (swap-state-locked! rm #(assoc % :reconcile r')))))
                    (.signalAll drain-cond)
                    (maybe-shutdown-executors-locked! rm)
                    (rm-settled? rm))
                  (catch Throwable _ (rm-settled? rm)))]
            (notify-if-settled! rm settled-now?)
            (when-let [rec @claimed-rec]
              (doseq [[_ dep-inst] (:dep-insts rec)]
                (schedule-drain-driver! rm dep-inst)))))
        (when @interrupted?
          (.interrupt (Thread/currentThread)))))))

(defn- schedule-drain-driver!
  [{:keys [lock ^Condition drain-cond state active-drivers ^ExecutorService retire-exec] :as rm} inst]
  (when-let [token
             (with-lock lock
               (let [rec (find-record @state inst)
                     ph (some-> rec :gate :phase)]
                 (when (and (not (.isShutdown retire-exec))
                            rec
                            (= :retiring (:origin rec))
                            (not (gate-terminal? ph))
                            (not (#{:stopping :stop-failed :stop-unknown} (:tag ph)))
                            (not (contains? @active-drivers inst)))
                   (let [t (Object.)]
                     (vswap! active-drivers assoc inst t)
                     t))))]
    (try
      (.submit retire-exec
        ^Runnable
        (fn []
          (let [interrupted? (volatile! false)]
            (try
              (loop []
                (let [step (drive-incarnation-stop! rm inst)]
                  (when (Thread/interrupted)
                    (vreset! interrupted? true))
                  (when-not (:claimed? step)
                    (let [continue?
                          (with-lock lock
                            (let [rec (find-record @state inst)
                                  ph (some-> rec :gate :phase)
                                  wait-ms
                                  (cond
                                    (nil? rec) nil
                                    (not= :retiring (:origin rec)) nil
                                    (gate-terminal? ph) nil
                                    (#{:stopping :stop-failed :stop-unknown} (:tag ph)) nil
                                    (and (= :draining (:tag ph))
                                         (empty? (:ext-leases (:gate rec)))
                                         (empty? (:dep-leases (:gate rec)))) 0
                                    (= :draining (:tag ph))
                                    (let [rem (- (long (:deadline ph)) (now-ms))]
                                      (if (<= rem 0) 0 (min 500 rem)))
                                    (= :quarantined (:tag ph))
                                    (when (and (empty? (:ext-leases (:gate rec)))
                                               (empty? (:dep-leases (:gate rec))))
                                      0)
                                    :else nil)]
                              (if (nil? wait-ms)
                                (do (release-driver-under-lock! rm inst token)
                                    false)
                                (do
                                  (when (pos? (long wait-ms))
                                    (try (.await drain-cond (long wait-ms) TimeUnit/MILLISECONDS)
                                         (catch InterruptedException _
                                           (vreset! interrupted? true))))
                                  true))))]
                      (when continue?
                        (recur))))))
              (catch Throwable t
                (let [ph (some-> (find-record @state inst) :gate :phase)]
                  (binding [*out* *err*]
                    (println "Warning: drain driver for incarnation" inst "in phase" ph "threw:"
                             (or (ex-message t) (.getSimpleName (class t)))))))
              (finally
                (release-driver-locked! rm inst token)
                (when @interrupted?
                  (.interrupt (Thread/currentThread))))))))
      (catch RejectedExecutionException _
        (release-driver-locked! rm inst token)))))

(defn- wait-until-closed!
  [{:keys [lock ^Condition drain-cond state] :as rm} insts timeout-ms]
  (let [budget-ms (max 100 (long timeout-ms))
        budget-ns (if (> budget-ms (quot Long/MAX_VALUE 1000000))
                    Long/MAX_VALUE
                    (* budget-ms 1000000))
        start-ns (System/nanoTime)
        interrupted? (volatile! false)]
    (doseq [inst insts] (schedule-drain-driver! rm inst))
    (try
      (loop []
        (let [check
              (with-lock lock
                (let [st @state
                      recs (mapv #(find-record st %) insts)
                      faulted (filterv #(and % (#{:stop-failed :stop-unknown} (:tag (:phase (:gate %))))) recs)
                      all-done? (every? #(or (nil? %) (gate-terminal? (:phase (:gate %)))) recs)]
                  (cond
                    (seq faulted) {:status :faulted :faulted (mapv :inst faulted)}
                    all-done? {:status :closed}
                    :else
                    (let [elapsed-ns (max 0 (unchecked-subtract (System/nanoTime) start-ns))
                          rem-ns (- budget-ns elapsed-ns)]
                      (if (<= rem-ns 0)
                        {:status :timeout}
                        (do
                          (try (.awaitNanos drain-cond rem-ns)
                               (catch InterruptedException _
                                 (vreset! interrupted? true)))
                          {:status :wait}))))))]
          (if (= :wait (:status check))
            (recur)
            check)))
      (finally
        (when @interrupted?
          (.interrupt (Thread/currentThread)))))))

(defn- rollback-staged! [{:keys [lock state default-drain-ms] :as rm} staged]
  (doseq [[_ s-inst] (reverse staged)]
    (with-lock lock
      (when-let [r' (retire-staged (:reconcile @state) s-inst (saturating-add-ms (now-ms) (long default-drain-ms)))]
        (swap-state-locked! rm #(assoc % :reconcile r'))))
    (wait-until-closed! rm [s-inst] default-drain-ms)))

(defn- acquire-inst-locked!
  [{:keys [lock ^Condition drain-cond state settlement] :as rm} st inst res-id]
  (when-let [rec (find-record st inst)]
    (when (= :open (:tag (:phase (:gate rec))))
      (when-let [[g' seq-no] (gate-acquire-ext (:gate rec))]
        (let [r' (store-update-rec (:reconcile st) inst #(assoc % :gate g'))
              handle (:handle (get (:handles st) inst))
              released (AtomicBoolean. false)
              st' (swap! state assoc :reconcile r')]
          (swap! settlement (fn [m] (-> m (update :leases inc) (assoc :retiring? (has-retiring-incarnations? st')))))
          (cond-> {:inst inst
                   :inc-id inst
                   :seq seq-no
                   :handle handle
                   :release! (fn []
                               (when (.compareAndSet released false true)
                                 (let [settled?
                                       (with-lock lock
                                         (when-let [r2 (gate-step-inst (:reconcile @state) inst
                                                                       {:tag :release-ext :inc inst :seq seq-no})]
                                           (swap! state assoc :reconcile r2)
                                           (.signalAll drain-cond))
                                         (let [ret? (has-retiring-incarnations? @state)
                                               snap (swap! settlement (fn [m] (-> m (update :leases dec) (assoc :retiring? ret?))))]
                                           (settled-snapshot? snap)))]
                                   (notify-if-settled! rm settled?)
                                   (schedule-drain-driver! rm inst))))}
            (some? res-id) (assoc :id res-id)))))))

(defn- complete-fault-resolution-locked!
  [{:keys [^Condition drain-cond] :as rm} st inst ev]
  (let [cur-rec (:reconcile st)
        rec-now (store-lookup cur-rec inst)
        cur-rec2 (release-all-tickets cur-rec inst rec-now)]
    (if-let [r' (resolve-fault-and-release-deps cur-rec2 inst ev)]
      (let [snap (try
                   (swap-state-locked!
                     rm
                     (fn [s] (-> s
                                 (assoc :reconcile (prune-terminal-config r' inst))
                                 (update :handles dissoc inst))))
                   (finally
                     (.signalAll drain-cond)))]
        {:resolved? true
         :rec rec-now
         :settled? (settled-snapshot? snap)})
      {:resolved? false :rec rec-now :settled? false})))

(defn- prepare-starts!
  [{:keys [lock ^Condition drain-cond state adapters] :as rm} to-start desired-specs kept-map]
  (let [staged (atom [])
        started-map (atom kept-map)]
    (try
      (doseq [res-id to-start]
        (let [spec (get desired-specs res-id)
              adapter (get adapters (:adapter spec))
              inst (with-lock lock
                     (let [res (reserve-inst (:reconcile @state) res-id spec)]
                       (when-not res
                         (throw (ex-info (str "Exclusive conflict reserving resource " res-id)
                                         {:reason :conflict-key-live :resource-id res-id
                                          :conflict-key (:conflict-key spec)})))
                       (let [[r' i] res]
                         (swap-state-locked! rm #(assoc % :reconcile r'))
                         i)))
              dep-handles
              (try
                (reduce (fn [dh d]
                          (let [dep-inst (get @started-map d)]
                            (with-lock lock
                              (let [r' (bind-dep (:reconcile @state) inst d dep-inst)]
                                (when-not r'
                                  (throw (ex-info (str "Failed to bind dependency " d " for " res-id)
                                                  {:reason :dep-bind-failed :resource-id res-id :dependency d})))
                                (swap-state-locked! rm #(assoc % :reconcile r'))
                                (assoc dh d (:handle (get (:handles @state) dep-inst)))))))
                        {} (:dep-set spec))
                (catch Throwable cause
                  (with-lock lock
                    (when-let [r' (abort-unused-and-release-deps (:reconcile @state) inst)]
                      (swap-state-locked! rm #(assoc % :reconcile (prune-terminal-config r' inst)))
                      (.signalAll drain-cond)))
                  (throw cause)))
              tid (with-lock lock
                    (let [[r' t] (acquire-ticket (:reconcile @state) inst)]
                      (swap-state-locked! rm #(assoc % :reconcile r'))
                      t))
              adapter-ctx
              (try
                ((:start adapter) {:id res-id :inst inst :config (:config spec) :deps dep-handles})
                (catch Throwable cause
                  (let [ed (ex-data cause)
                        cleanup-status (:cordis/cleanup-status ed)
                        partial-ctx (:cordis/partial-ctx ed)
                        explicit-partial? (or (true? (:cordis/partial-allocation? ed))
                                              (some? partial-ctx)
                                              (contains? #{:failed :unknown} cleanup-status))
                        confirmed-clean? (and (not explicit-partial?)
                                              (or (= :confirmed cleanup-status)
                                                  (true? (:cordis/zero-allocation? ed))
                                                  (true? (:start-atomic? adapter))))]
                    (with-lock lock
                      (let [r1 (or (abort-with-partial-inst (:reconcile @state) inst) (:reconcile @state))]
                        (if confirmed-clean?
                          (let [r2 (or (release-ticket r1 inst tid {:tag :confirmed-released}) r1)
                                r3 (or (confirm-close-and-release-deps r2 inst true) r2)]
                            (swap-state-locked! rm #(assoc % :reconcile (prune-terminal-config r3 inst)))
                            (.signalAll drain-cond))
                          (let [err-msg (err-msg-of cause)
                                failed? (= :failed cleanup-status)
                                t-outcome (if failed?
                                            {:tag :release-failed :err err-msg}
                                            {:tag :release-unknown})
                                r2 (or (release-ticket r1 inst tid t-outcome) r1)
                                g-event (if failed?
                                          {:tag :fail-stop :err err-msg}
                                          {:tag :unknown-stop})
                                r3 (or (gate-step-inst r2 inst g-event) r2)]
                            (swap-state-locked!
                              rm
                              (fn [s]
                                (cond-> (assoc s :reconcile r3)
                                  (some? partial-ctx)
                                  (assoc-in [:handles inst]
                                            {:handle (:handle partial-ctx)
                                             :adapter-ctx partial-ctx
                                             :adapter adapter}))))
                            (.signalAll drain-cond))))))
                  (throw cause)))]
          (with-lock lock
            (let [r1 (or (release-ticket (:reconcile @state) inst tid {:tag :confirmed-released})
                         (:reconcile @state))
                  r2 (stage-ready r1 inst)]
              (when-not r2
                (throw (ex-info (str "Failed to stage resource " res-id) {:resource-id res-id :inst inst})))
              (swap-state-locked!
                rm
                (fn [s]
                  (-> s
                      (assoc :reconcile r2)
                      (assoc-in [:handles inst]
                                {:handle (:handle adapter-ctx)
                                 :adapter-ctx adapter-ctx
                                 :adapter adapter}))))))
          (swap! staged conj [res-id inst])
          (swap! started-map assoc res-id inst)))
      {:staged @staged :new-current-map @started-map}
      (catch Throwable cause
        (rollback-staged! rm @staged)
        (throw cause)))))

(defn- publish-prepared-commit!
  "Shared locked final publication for Branch A and Branch B step B3.
  Validates transaction fence, commits published state, advances revision,
  clears `:active-tx`, signals `drain-cond`, and rolls back newly staged
  incarnations outside the lock on failure."
  [{:keys [lock ^Condition drain-cond state settlement] :as rm}
   tx-id staged new-current-map deadline commit-published-fn fence-msg publish-fail-msg]
  (let [new-current-pairs (mapv (fn [k] [k (get new-current-map k)]) (sort (keys new-current-map)))]
    (try
      (let [deadline-ms (if (fn? deadline) (long (deadline)) (long deadline))]
        (with-lock lock
          (let [st @state]
            (assert-tx-fence-locked! st tx-id fence-msg)
            (let [old-insts (set (map second (:current (:reconcile st))))
                  new-insts (set (map second new-current-pairs))
                  r' (publish-commit (:reconcile st) new-current-pairs deadline-ms)]
              (when-not r'
                (throw (ex-info publish-fail-msg {:reason :publish-failed})))
              ;; Publish :retiring? true BEFORE commit-published-fn exposes the new snapshot
              ;; so lock-free sweeps can never observe an updated snapshot with stale settlement.
              (when (has-retiring-incarnations? {:reconcile r'})
                (swap! settlement assoc :retiring? true))
              (let [res (try
                          (commit-published-fn)
                          (catch Throwable cause
                            (swap! settlement assoc :retiring? (has-retiring-incarnations? @state))
                            (throw cause)))]
                (swap-state-locked!
                  rm
                  (fn [s]
                    (-> s
                        (assoc :reconcile r')
                        (update :revision inc)
                        (assoc :status {:tag :converged})
                        (assoc :active-tx nil))))
                (.signalAll drain-cond)
                {:result res :retired (vec (set/difference old-insts new-insts))})))))
      (catch Throwable cause
        (rollback-staged! rm staged)
        (throw cause)))))

(defn- reconcile-commit!
  [{:keys [lock ^Condition drain-cond state adapters default-drain-ms] :as rm}
   desired-raw-map commit-published-fn]
  (validate-spec-map! desired-raw-map adapters)
  (let [desired-specs (into {} (map (fn [[k v]] [k (normalize-effective-spec k v adapters default-drain-ms)])) desired-raw-map)
        desired-pairs (mapv (fn [k] [k (get desired-specs k)]) (sort (keys desired-specs)))
        plan-info
        (with-lock lock
          (let [st @state]
            (verify-edit-phase-locked! st)
            (when (:active-tx st)
              (throw (ex-info "Concurrent write transaction already active" {:reason :tx-active})))
            (let [dp (diff-plan (:reconcile st) desired-pairs)]
              (when (= :branch-b (:branch dp))
                (doseq [b-inst (:blocker-closure dp)]
                  (when-let [rec (find-record st b-inst)]
                    (when (#{:stop-failed :stop-unknown} (:tag (:phase (:gate rec))))
                      (throw (ex-info (str "Cannot replace exclusive resource: blocker incarnation "
                                           b-inst " is faulted (" (:tag (:phase (:gate rec))) ")")
                                      {:reason :exclusive-blocker-faulted
                                       :inst b-inst
                                       :resource-id (:id rec)
                                       :phase (:phase (:gate rec))}))))))
              (let [tx-id (:next-tx st)]
                (swap-state-locked!
                  rm
                  (fn [s]
                    (-> s
                        (assoc :active-tx {:tx-id tx-id
                                           :expected-rev (:revision s)
                                           :kind (if (= :branch-b (:branch dp)) :exclusive :overlap)})
                        (assoc :next-tx (inc tx-id)))))
                {:dp dp :tx-id tx-id :st @state}))))
        {:keys [dp tx-id]} plan-info]
    (try
      (if (= :branch-a (:branch dp))
        ;; ---- Branch A: Atomic Prepare-Publish-Drain ----
        (let [cur-map (current-map-of (:reconcile (:st plan-info)))
              kept-map (select-keys cur-map (:to-keep dp))
              retiring-drain-ms
              (long
                (reduce max (long default-drain-ms)
                        (keep (fn [id]
                                (when-let [inst (get cur-map id)]
                                  (some-> (find-record (:st plan-info) inst) :spec :drain-timeout-ms)))
                              (:to-stop dp))))
              {:keys [staged new-current-map]} (prepare-starts! rm (:to-start dp) desired-specs kept-map)
              {:keys [result retired]}
              (publish-prepared-commit! rm tx-id staged new-current-map
                                        #(saturating-add-ms (now-ms) retiring-drain-ms)
                                        commit-published-fn
                                        "Transaction fence invalidated before publish"
                                        "Failed to publish resource commit")]
          (doseq [inst retired]
            (schedule-drain-driver! rm inst))
          result)

        ;; ---- Branch B: Fenced Phase-Preserving Exclusive Cutover ----
        (let [kept-ids (:to-keep dp)
              unavail (vec (distinct (concat (:to-stop dp) (:to-start dp))))
              blocker-drain-ms
              (long
                (reduce max (long default-drain-ms)
                        (concat
                          (map #(:drain-timeout-ms (get desired-specs %) default-drain-ms) (:to-start dp))
                          (keep (fn [b-inst]
                                  (some-> (find-record (:st plan-info) b-inst) :spec :drain-timeout-ms))
                                (:blocker-closure dp)))))
              deadline (saturating-add-ms (now-ms) blocker-drain-ms)
              mark-degraded!
              (fn [reason]
                (with-lock lock
                  (swap-state-locked!
                    rm
                    (fn [s]
                      (if (= tx-id (:tx-id (:active-tx s)))
                        (-> s
                            (update :revision inc)
                            (assoc :status {:tag :degraded :tx-id tx-id
                                            :unavailable unavail
                                            :reason reason})
                            (assoc :active-tx nil))
                        s)))
                  (.signalAll drain-cond)))
              withdrawn? (volatile! false)]
          (try
            (let [withdrawn-insts
                  (with-lock lock
                    (let [st @state]
                      (assert-tx-fence-locked! st tx-id "Transaction fence invalidated before exclusive withdrawal")
                      (let [old-insts (set (map second (:current (:reconcile st))))
                            r' (withdraw-for-close-or-exclusive (:reconcile st) kept-ids deadline)]
                        (when-not r'
                          (throw (ex-info "Failed to withdraw exclusive resources (dependency closure violated)"
                                          {:reason :withdraw-failed :kept-ids kept-ids})))
                        (let [kept-insts (set (map second (:current r')))
                              next-rev (inc (:revision st))]
                          (vreset! withdrawn? true)
                          (swap-state-locked!
                            rm
                            (fn [s]
                              (-> s
                                  (assoc :reconcile r')
                                  (assoc :revision next-rev)
                                  (assoc :status {:tag :transitioning :tx-id tx-id :unavailable unavail})
                                  (assoc-in [:active-tx :expected-rev] next-rev))))
                          (vec (set/union (set (:blocker-closure dp))
                                          (set/difference old-insts kept-insts)))))))
                  wait-res (wait-until-closed! rm withdrawn-insts blocker-drain-ms)]
              (when (not= :closed (:status wait-res))
                (throw (ex-info (str "Exclusive resource drain failed (" (:status wait-res) ")")
                                (assoc wait-res :reason :exclusive-drain-failed :unavailable unavail))))
              (let [kept-map (select-keys (current-map-of (:reconcile @state)) kept-ids)
                    {:keys [staged new-current-map]} (prepare-starts! rm (:to-start dp) desired-specs kept-map)]
                (:result
                  (publish-prepared-commit! rm tx-id staged new-current-map deadline commit-published-fn
                                            "Transaction fence invalidated before exclusive publish"
                                            "Failed to publish exclusive commit"))))
            (catch Throwable cause
              (when @withdrawn?
                (try
                  (let [ed (ex-data cause)
                        reason (if (= :exclusive-drain-failed (:reason ed))
                                 (:status ed)
                                 (err-msg-of cause))]
                    (mark-degraded! reason))
                  (finally
                    (let [retiring-now (with-lock lock
                                         (vec (keep (fn [[inst rec]]
                                                      (when (and (= :retiring (:origin rec))
                                                                 (not (gate-terminal? (:phase (:gate rec)))))
                                                        inst))
                                                    (live-store-entries (:reconcile @state)))))]
                      (doseq [inst retiring-now]
                        (schedule-drain-driver! rm inst))))))
              (throw cause)))))
      (catch Throwable cause
        (with-lock lock
          (when (= tx-id (:tx-id (:active-tx @state)))
            (swap-state-locked! rm #(assoc % :active-tx nil))
            (.signalAll drain-cond)))
        (throw cause)))))

(defn- close-app!
  [{:keys [lock ^Condition drain-cond state settlement default-drain-ms] :as rm}
   {:keys [drain-timeout-ms on-withdraw!]}]
  (let [timeout (validate-timeout-ms! (if (some? drain-timeout-ms) drain-timeout-ms default-drain-ms)
                                      :drain-timeout-ms)
        interrupted? (volatile! false)
        step1
        (with-lock lock
          (when (= :open (:app-phase @state))
            (swap-state-locked! rm #(assoc % :close-pending true)))
          (loop []
            (let [st @state]
              (cond
                (= :closed (:app-phase st))
                {:already-closed? true :summary (:close-summary st)}

                (:close-error st)
                {:close-error (:close-error st)}

                (not= :open (:app-phase st))
                {:in-progress? true}

                (some? (:active-tx st))
                (do
                  (try (.await drain-cond 1000 TimeUnit/MILLISECONDS)
                       (catch InterruptedException _ (vreset! interrupted? true)))
                  (recur))

                :else
                (let [tx-id (:next-tx st)
                      deadline (saturating-add-ms (now-ms) timeout)]
                  (try
                    (let [r' (withdraw-for-close-or-exclusive (:reconcile st) [] deadline)]
                      (when-not r'
                        (throw (ex-info "Failed to withdraw resources for application close"
                                        {:reason :close-withdraw-failed})))
                      ;; Mark retirement visible in `settlement` BEFORE on-withdraw! exposes
                      ;; the closed application snapshot to lock-free namespace sweeps.
                      (when (has-retiring-incarnations? {:reconcile r'})
                        (swap! settlement assoc :retiring? true))
                      (when (ifn? on-withdraw!)
                        (on-withdraw!))
                      (let [live-insts (mapv first (live-store-entries r'))]
                        (swap-state-locked!
                          rm
                          (fn [s]
                            (-> s
                                (assoc :app-phase :closing)
                                (assoc :reconcile r')
                                (update :revision inc)
                                (assoc :status {:tag :closing})
                                (assoc :active-tx {:tx-id tx-id
                                                   :expected-rev (inc (:revision s))
                                                   :kind :close})
                                (assoc :next-tx (inc tx-id)))))
                        {:owner? true :live-insts live-insts}))
                    (catch Throwable cause
                      (swap-state-locked! rm #(assoc % :close-error cause :active-tx nil))
                      (.signalAll drain-cond)
                      {:close-error cause})))))))]
    (try
      (cond
        (:close-error step1)
        (throw ^Throwable (:close-error step1))

        (:already-closed? step1)
        (:summary step1)

        (:in-progress? step1)
        (loop []
          (let [[tag val]
                (with-lock lock
                  (let [st @state]
                    (cond
                      (= :closed (:app-phase st)) [:ok (:close-summary st)]
                      (:close-error st) [:err (:close-error st)]
                      :else (do (try (.await drain-cond 1000 TimeUnit/MILLISECONDS)
                                     (catch InterruptedException _ (vreset! interrupted? true)))
                                [:wait nil]))))]
            (case tag
              :ok val
              :err (throw ^Throwable val)
              :wait (recur))))

        :else
        (try
          (let [all-live (:live-insts step1)]
            (when (seq all-live)
              (wait-until-closed! rm all-live timeout))
            (with-lock lock
              (let [store (:store (:reconcile @state))
                    by-phase (fn [pred] (vec (keep (fn [[inst rec]] (when (pred (:phase (:gate rec))) inst)) store)))
                    summary {:closed (by-phase #(= :closed (:tag %)))
                             :draining (by-phase #(= :draining (:tag %)))
                             :quarantined (by-phase #(= :quarantined (:tag %)))
                             :stopping-in-progress (by-phase #(= :stopping (:tag %)))
                             :faults (vec (keep (fn [[inst rec]]
                                                  (let [ph (:phase (:gate rec))]
                                                    (when (#{:stop-failed :stop-unknown} (:tag ph))
                                                      {:inst inst :id (:id rec) :phase ph})))
                                                store))}]
                (swap-state-locked!
                  rm
                  (fn [s]
                    (-> s
                        (assoc :app-phase :closed)
                        (update :revision inc)
                        (assoc :status {:tag :closed :summary summary})
                        (assoc :active-tx nil)
                        (assoc :close-summary summary))))
                (.signalAll drain-cond)
                (maybe-shutdown-executors-locked! rm)
                summary)))
          (catch Throwable cause
            (with-lock lock
              (swap-state-locked! rm #(assoc % :close-error cause :active-tx nil))
              (.signalAll drain-cond))
            (throw cause))))
      (finally
        (when @interrupted?
          (.interrupt (Thread/currentThread)))))))

(defn- resolve-fault!
  [{:keys [lock ^Condition drain-cond state adapters fault-resolving] :as rm} inst evidence]
  (let [ev (or evidence :adapter-confirmed)
        _ (when-not (#{:adapter-confirmed :operator-force-ack} ev)
            (throw (ex-info (str "Invalid fault resolution evidence: " ev)
                            {:reason :invalid-evidence :evidence ev})))
        fault-rec (volatile! nil)
        post-done? (volatile! false)
        check-fault-locked!
        (fn [st]
          (let [rec (find-record st inst)]
            (when-not (and rec (#{:stop-failed :stop-unknown} (:tag (:phase (:gate rec)))))
              (throw (ex-info (str "Incarnation " inst " is not faulted")
                              {:reason :not-faulted :inst inst})))
            (when (contains? @fault-resolving inst)
              (throw (ex-info (str "Fault resolution already in progress for incarnation " inst)
                              {:reason :resolve-in-progress :inst inst})))
            (vreset! fault-rec rec)
            rec))]
    (try
      (let [{:keys [resolved? rec settled?]}
            (if (= ev :operator-force-ack)
              (with-lock lock
                (try
                  (let [st @state
                        _ (check-fault-locked! st)]
                    (complete-fault-resolution-locked! rm st inst ev))
                  (finally
                    (maybe-shutdown-executors-locked! rm))))
              (let [{:keys [hinfo rec]}
                    (with-lock lock
                      (let [st @state
                            rec (check-fault-locked! st)]
                        (vswap! fault-resolving conj inst)
                        {:hinfo (get (:handles st) inst) :rec rec}))]
                (try
                  (let [adapter (or (:adapter hinfo) (get adapters (:adapter (:spec rec))))
                        stop-res (if (and adapter (:stop adapter) (:adapter-ctx hinfo))
                                   ((:stop adapter) (:adapter-ctx hinfo) {:forced? true :inst inst :id (:id rec)})
                                   (throw (ex-info (str "Cannot retry adapter stop without adapter stop handler and context for incarnation " inst
                                                        " (use :operator-force-ack after manual cleanup)")
                                                   {:reason :missing-adapter-ctx :inst inst})))]
                    (when-not (:confirmed? stop-res)
                      (throw (ex-info (str "Retry stop did not confirm close for incarnation " inst)
                                      (assoc stop-res :reason :retry-stop-failed :inst inst)))))
                  (with-lock lock (complete-fault-resolution-locked! rm @state inst ev))
                  (finally
                    (with-lock lock
                      (vswap! fault-resolving disj inst)
                      (maybe-shutdown-executors-locked! rm))))))]
        (when-not resolved?
          (throw (ex-info (str "Could not resolve fault for incarnation " inst " (dependencies or tickets still held)")
                          {:reason :fault-resolve-blocked :inst inst :evidence ev})))
        (vreset! post-done? true)
        (notify-if-settled! rm settled?)
        (doseq [[_ dep-inst] (:dep-insts rec)]
          (schedule-drain-driver! rm dep-inst))
        {:inst inst :resolved? true :evidence ev})
      (finally
        ;; If a terminal watch threw AFTER resolving the fault, still run post-publication
        ;; cleanup (executor shutdown, settlement notification, and dependent drain drivers).
        (when (and (not @post-done?)
                   @fault-rec
                   (= :closed (some-> (find-record @state inst) :gate :phase :tag)))
          (let [settled-now?
                (try
                  (with-lock lock
                    (.signalAll drain-cond)
                    (maybe-shutdown-executors-locked! rm)
                    (rm-settled? rm))
                  (catch Throwable _ (rm-settled? rm)))]
            (notify-if-settled! rm settled-now?)
            (doseq [[_ dep-inst] (:dep-insts @fault-rec)]
              (schedule-drain-driver! rm dep-inst))))))))

(defn- inspect-resources* [{:keys [state]}]
  (let [st @state
        r (:reconcile st)]
    {:app-phase (:app-phase st)
     :revision (:revision st)
     :status (:status st)
     :current (current-map-of r)
     :incarnations
     (mapv (fn [[inst rec]]
             {:inst inst
              :id (:id rec)
              :origin (:origin rec)
              :adapter (:adapter (:spec rec))
              :overlap (:overlap (:spec rec))
              :conflict-key (:conflict-key (:spec rec))
              :dep-insts (:dep-insts rec)
              :phase (:phase (:gate rec))
              :ext-leases (:ext-leases (:gate rec))
              :dep-leases (:dep-leases (:gate rec))
              :stop-claims (:stop-claims (:gate rec))})
           (:store r))}))

(defn- list-faults* [{:keys [state]}]
  (vec (keep (fn [[inst rec]]
               (let [ph (:phase (:gate rec))]
                 (when (#{:stop-failed :stop-unknown} (:tag ph))
                   {:inst inst :id (:id rec) :phase ph :adapter (:adapter (:spec rec))})))
             (live-store-entries (:reconcile @state)))))

(defn- resource-value* [{:keys [lock state]} res-id]
  (with-lock lock
    (let [st @state
          unavail (set (:unavailable (:status st)))]
      (when-not (admitting-open? st)
        (let [eff-phase (non-open-phase st)]
          (throw (ex-info (str "Application is not open (phase: " eff-phase ")")
                          {:reason :app-closing :app-phase eff-phase :resource-id res-id}))))
      (when (contains? unavail res-id)
        (throw (ex-info (str "Resource " res-id " is temporarily unavailable")
                        {:reason :resource-unavailable :resource-id res-id :status (:status st)})))
      (let [inst (current-lookup (:reconcile st) res-id)]
        (when-not inst
          (throw (ex-info (str "Unknown managed resource: " res-id)
                          {:reason :unknown-resource :resource-id res-id})))
        (let [rec (find-record st inst)]
          (when-not (and rec (= :open (:tag (:phase (:gate rec)))))
            (throw (ex-info (str "Resource " res-id " is not open")
                            {:reason :resource-unavailable :resource-id res-id
                             :phase (some-> rec :gate :phase)})))
          (:handle (get (:handles st) inst)))))))

(defn make-resource-manager
  "Create the live host ResourceManager coordinating:
  - Epoch-pinned LeaseGates
  - Branch A (Atomic Prepare-Publish-Drain) & Branch B (Fenced Exclusive Cutover)
  - Background retirement drain/stop driver
  - CloseApp drain & immutable CloseSummary"
  [{:keys [adapters default-drain-timeout-ms on-drain-settled!]}]
  (let [lock (ReentrantLock.)
        drain-cond (.newCondition lock)
        state (atom {:reconcile reconcile-empty
                     :handles {}
                     :app-phase :open
                     :close-pending false
                     :revision 0
                     :status {:tag :converged}
                     :active-tx nil
                     :next-tx 0
                     :close-summary nil})
        rm {:adapters (merge (builtin-adapters) (or adapters {}))
            :default-drain-ms (validate-timeout-ms! (if (some? default-drain-timeout-ms) default-drain-timeout-ms 5000)
                                                    :default-drain-timeout-ms)
            :lock lock
            :drain-cond drain-cond
            :state state
            :settlement (atom {:leases 0 :stops 0 :retiring? false})
            :active-drivers (volatile! {})
            :fault-resolving (volatile! #{})
            :retire-exec (Executors/newCachedThreadPool (daemon-thread-factory "cordis-retire"))
            :stop-exec (Executors/newCachedThreadPool (daemon-thread-factory "cordis-stop"))
            :on-drain-settled! on-drain-settled!}
        acquire-single! (fn [res-id]
                          (with-lock lock
                            (let [st @state
                                  unavail (set (:unavailable (:status st)))]
                              (when (and (admitting-open? st) (not (contains? unavail res-id)))
                                (when-let [inst (current-lookup (:reconcile st) res-id)]
                                  (acquire-inst-locked! rm st inst res-id))))))]
    {:adapters (:adapters rm)
     :state state
     :lock lock
     :acquire-single! acquire-single!
     :acquire-inc! (fn [inst]
                     (with-lock lock
                       (let [st @state]
                         (when (admitting-open? st)
                           (acquire-inst-locked! rm st inst nil)))))
     :verify-edit-phase! (fn [] (with-lock lock (verify-edit-phase-locked! @state)))
     :commit-no-resources! (fn [commit-published-fn]
                             (with-lock lock
                               (verify-edit-phase-locked! @state)
                               (commit-published-fn)))
     :reconcile-commit! (fn
                          ([desired-raw-map commit-published-fn]
                           (reconcile-commit! rm desired-raw-map commit-published-fn))
                          ([desired-raw-map commit-published-fn _opts]
                           (reconcile-commit! rm desired-raw-map commit-published-fn)))
     :close-app! (fn [opts] (close-app! rm opts))
     :resolve-fault! (fn [inst evidence] (resolve-fault! rm inst evidence))
     :inspect-resources (fn [] (inspect-resources* rm))
     :list-faults (fn [] (list-faults* rm))
     :resource-value (fn [res-id] (resource-value* rm res-id))
     :with-resource (fn [res-id f]
                      (let [leased (acquire-single! res-id)]
                        (when-not leased
                          (throw (ex-info (str "Resource " res-id " is not open")
                                          {:reason :resource-unavailable :resource-id res-id})))
                        (try
                          (f (:handle leased))
                          (finally ((:release! leased))))))
     :settled? (fn [] (rm-settled? rm))
     :has-current? (fn [] (boolean (seq (:current (:reconcile @state)))))
     :app-phase (fn [] (:app-phase @state))
     :admitting-open? (fn [] (admitting-open? @state))
     :signal-drain! (fn [] (with-lock lock (.signalAll ^Condition drain-cond)))
     :retire-exec (:retire-exec rm)
     :stop-exec (:stop-exec rm)}))
