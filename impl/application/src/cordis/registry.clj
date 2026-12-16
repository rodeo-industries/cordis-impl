(ns ^:no-doc cordis.registry
  "Verified-kernel-backed entrypoint, plugin fiber, and lifecycle operations.
  Every entrypoint slot, dependency route, extension operation, and owned child
  entrypoint is executed through cordis.core/step. The host drives quiescence
  scheduling over the immutable kernel cut and validates slot constraints."
  (:require [clojure.set :as set]
            [cordis.core :as core]))

(def initial
  {:cut core/initial
   :active-providers {}
   :inactive-waiters {}
   :owned-names #{}
   :program {}
   :draws {}
   :op-specs {}
   :seq 0
   :handles {}
   :actor->handle {}})

(defn- fail [message data] (throw (ex-info message data)))

(defn check-fields [m allowed]
  (when-not (and (map? m) (every? allowed (keys m)))
    (fail "Unexpected options or fields" {:allowed allowed :received m})))

(def ^:private defaults
  {:accepts? (constantly true)
   :unmodifiable false
   :allow-constraint-rewrite false
   :ownership :shared
   :entry-accepts? nil})

(def ^:private option-keys (set (keys defaults)))

(defn- options-for [options]
  (check-fields options option-keys)
  (let [{:keys [accepts? unmodifiable allow-constraint-rewrite ownership entry-accepts?] :as opts}
        (merge defaults options)]
    (when-not (and (ifn? accepts?)
                   (boolean? unmodifiable)
                   (boolean? allow-constraint-rewrite)
                   (contains? #{:shared :disjoint} ownership)
                   (or (nil? entry-accepts?) (ifn? entry-accepts?)))
      (fail "Invalid entrypoint options" {:options options}))
    (when (and (= ownership :disjoint) allow-constraint-rewrite)
      (fail "Constraint replacement is disabled for :disjoint slots" {:options options}))
    opts))

(defn- check-slot-value [name options value]
  (when (= :disjoint (:ownership options))
    (when (or (not (map? value)) (instance? clojure.lang.Sorted value))
      (fail "Disjoint slot requires a plain persistent map" {:name name :reason :sorted-map-forbidden})))
  (when-not ((:accepts? options) value)
    (fail "Definition rejected by entrypoint predicate" {:name name}))
  value)

(defn- init-owners [options value]
  (if (and (= :disjoint (:ownership options)) (map? value))
    (into {} (map (fn [[k _]] [k nil])) value)
    {}))

;; ---- Pure lawful Slot operations (executed inside cordis.core :provide / :operate) ----

(defn- key-tag-rank [x]
  (cond
    (nil? x) 0
    (boolean? x) 1
    (integer? x) 2
    (float? x) 3
    (number? x) 4
    (string? x) 5
    (keyword? x) 6
    :else 7))

(defn- float-rank ^long [^double d]
  (let [bits (cond
               (Double/isNaN d) (long 0x7ff8000000000000)
               (== d 0.0) (long 0)
               :else (Double/doubleToRawLongBits d))]
    (if (neg? bits)
      (bit-not bits)
      (bit-xor bits Long/MIN_VALUE))))

(defn- canonical-key-compare
  "Strict total deterministic key comparator matching Lean `kwLt` for keywords
  (nil-namespace before namespaced, UTF-16 code units), with disjoint type-tag
  ranking so mixed-type keys are always strictly transitive (no TimSort cycles)
  and distinct numeric classes (e.g. 0 vs 0.0) are deterministically ordered."
  [a b]
  (let [ta (key-tag-rank a)
        tb (key-tag-rank b)]
    (if (not= ta tb)
      (Integer/compare ta tb)
      (case (int ta)
        0 0
        1 (Boolean/compare (boolean a) (boolean b))
        2 (let [c (compare (bigint a) (bigint b))]
            (if (not= 0 c) c (compare (.getName (class a)) (.getName (class b)))))
        3 (let [c (Long/compareUnsigned (float-rank (double a)) (float-rank (double b)))]
            (if (not= 0 c) c (compare (.getName (class a)) (.getName (class b)))))
        4 (let [c (compare (rationalize a) (rationalize b))]
            (if (not= 0 c)
              c
              (let [cn (compare (.getName (class a)) (.getName (class b)))]
                (if (not= 0 cn)
                  cn
                  (if (and (instance? java.math.BigDecimal a) (instance? java.math.BigDecimal b))
                    (Integer/compare (.scale ^java.math.BigDecimal a) (.scale ^java.math.BigDecimal b))
                    0)))))
        5 (compare ^String a ^String b)
        6 (let [nsa (namespace a) nsb (namespace b)]
            (cond
              (and (nil? nsa) (some? nsb)) -1
              (and (some? nsa) (nil? nsb)) 1
              (and (some? nsa) (some? nsb) (not= nsa nsb)) (compare nsa nsb)
              :else (compare (name a) (name b))))
        (compare (str (.getName (class a)) ":" (pr-str a))
                 (str (.getName (class b)) ":" (pr-str b)))))))

(defn- sorted-map-entries [m]
  (sort (fn [[k1 _] [k2 _]] (canonical-key-compare k1 k2)) (seq m)))

(defn- accepted [name options value]
  (check-slot-value name options value)
  (when (and (= :disjoint (:ownership options)) (:entry-accepts? options))
    (let [ep (:entry-accepts? options)]
      (doseq [[k v] (sorted-map-entries value)]
        (when-not (ep k v)
          (fail "Base entry rejected by disjoint slot predicate" {:name name :key k :reason :invalid-entry})))))
  value)

(defn- check-plain-map! [name m]
  (when (or (not (map? m)) (instance? clojure.lang.Sorted m))
    (fail "Disjoint contribution requires a plain persistent map"
          {:name name :reason :sorted-map-forbidden})))

(defn- deep-merge-defaults
  "Merge default-val into existing without overwriting existing keys at any nesting depth."
  [existing default-val]
  (if (and (map? existing) (map? default-val))
    (reduce-kv (fn [acc k v]
                 (if (contains? acc k)
                   (let [cur (get acc k)]
                     (if (and (map? cur) (map? v))
                       (assoc acc k (deep-merge-defaults cur v))
                       acc))
                   (assoc acc k v)))
               existing
               default-val)
    existing))

(defn- layer-rank [{:keys [order child-index]}]
  [order child-index])

(defn- ordered-layers [layers]
  (sort-by layer-rank (vals layers)))

(defn- apply-disjoint-contrib [name value options owners layer contrib]
  (check-plain-map! name value)
  (check-plain-map! name contrib)
  (let [entries (sorted-map-entries contrib)
        entry-pred (:entry-accepts? options)]
    ;; Precedence: .invalidEntry BEFORE .keyConflict in canonical key order!
    (when entry-pred
      (doseq [[k v] entries]
        (when-not (entry-pred k v)
          (fail "Disjoint slot entry rejected by entry predicate"
                {:name name :key k :layer-id (:id layer) :rank (layer-rank layer) :reason :invalid-entry}))))
    (doseq [[k _] entries]
      (when (contains? value k)
        (fail "Disjoint slot key conflict"
              {:name name :key k :existing-owner (get owners k)
               :layer-id (:id layer) :rank (layer-rank layer) :reason :key-conflict})))
    (let [next-val (reduce (fn [m [k v]] (assoc m k v)) value entries)
          next-owners (reduce (fn [om [k _]] (assoc om k (:id layer))) owners entries)]
      [(check-slot-value name options next-val) options next-owners])))

(defn- apply-layer [name [value options owners] layer]
  (let [kind (:kind layer)
        disjoint? (= :disjoint (:ownership options))]
    (when (and disjoint? (not (#{:assoc-unique :merge-unique} kind)))
      (fail "Only :assoc-unique and :merge-unique extensions are allowed on :disjoint slots"
            {:name name :kind kind :reason :disjoint-op-forbidden}))
    (case kind
      :assoc-unique
      (apply-disjoint-contrib name value options owners layer {(:key layer) (:value layer)})

      :merge-unique
      (apply-disjoint-contrib name value options owners layer (:values layer))

      :assoc
      (do
        (when-not (map? value)
          (fail "Expected a map entrypoint for :assoc extension" {:name name}))
        [(accepted name options (assoc value (:key layer) (:value layer))) options owners])

      :merge
      (do
        (when-not (map? value)
          (fail "Expected a map entrypoint for :merge extension" {:name name}))
        [(accepted name options (merge value (:values layer))) options owners])

      :merge-defaults
      (do
        (when-not (map? value)
          (fail "Expected a map entrypoint for :merge-defaults extension" {:name name}))
        [(accepted name options (deep-merge-defaults value (:values layer))) options owners])

      :conj
      (do
        (when-not (coll? value)
          (fail "Expected a collection entrypoint for :conj extension" {:name name}))
        [(accepted name options (conj value (:value layer))) options owners])

      :transform
      (let [options (if (:has-rewrite? layer)
                      (if (:allow-constraint-rewrite options)
                        (assoc options :accepts? (or (:replace-accepts? layer) (:accepts? defaults)))
                        (fail "Constraint replacement is disabled" {:name name}))
                      options)]
        [(accepted name options ((:transform layer) value)) options owners]))))

(defn recoverable-throwable? [cause]
  (or (instance? Exception cause)
      (instance? AssertionError cause)
      (instance? LinkageError cause)))

(defn- recompute-slot-result [name base options layers]
  (try
    (when (and (:unmodifiable options) (seq layers))
      (fail "Entrypoint is unmodifiable" {:name name}))
    (let [init-val (accepted name options base)
          init-owners-map (init-owners options init-val)
          initial [init-val options init-owners-map]]
      (loop [[layer & more] (ordered-layers layers)
             state initial]
        (if-not layer
          {:value (nth state 0) :effective-options (nth state 1)
           :owners (nth state 2)
           :error nil :error-rank nil}
          (let [step (try
                       {:ok (apply-layer name state layer)}
                       (catch Throwable cause
                         (if (recoverable-throwable? cause)
                           {:error cause :error-rank (layer-rank layer)}
                           (throw cause))))]
            (if (:error step)
              {:value base :effective-options options :owners init-owners-map
               :error (:error step) :error-rank (:error-rank step)}
              (recur more (:ok step)))))))
    (catch Throwable cause
      (if (recoverable-throwable? cause)
        {:value base :effective-options options :owners {} :error cause :error-rank nil}
        (throw cause)))))

(defn- slot-result [slot]
  (force (:computed slot)))

(defn- add-rank [ranks r]
  (update (or ranks (sorted-map)) r (fnil inc 0)))

(defn- remove-rank [ranks r]
  (when ranks
    (let [c (get ranks r)]
      (cond
        (nil? c) ranks
        (<= c 1) (dissoc ranks r)
        :else (assoc ranks r (dec c))))))

(defn- max-rank-of [ranks layers]
  (if ranks
    (when (seq ranks) (key (first (rseq ranks))))
    (reduce (fn [best l]
              (let [r (layer-rank l)]
                (if (or (nil? best) (pos? (compare r best))) r best)))
            nil (vals layers))))

(defn- make-slot [name base options]
  (let [value (accepted name options base)]
    {:base value :options options :layers {} :ranks (sorted-map) :max-rank nil
     :computed {:value value :effective-options options :owners (init-owners options value)
                :error nil :error-rank nil}}))

(defn- add-layer-to-slot [name {:keys [base options layers ranks max-rank computed] :as slot} layer]
  (let [rank (layer-rank layer)
        prev (get layers (:id layer))
        ranks0 (if prev (remove-rank ranks (layer-rank prev)) ranks)
        next-ranks (add-rank ranks0 rank)
        is-tail? (or (nil? max-rank) (pos? (compare rank max-rank)))
        next-layers (assoc layers (:id layer) layer)
        next-max (if (and is-tail? (nil? prev)) rank (max-rank-of next-ranks next-layers))
        ready-cur (when (or (not (delay? computed)) (realized? computed))
                    (if (delay? computed) @computed computed))]
    (if (and is-tail? (nil? prev) ready-cur (nil? (:error ready-cur)))
      ;; True O(1) tail append: passes the exact published value/callable to the new layer.
      (let [next-computed
            (try
              (let [[value eff-opts owners]
                    (apply-layer name [(:value ready-cur) (:effective-options ready-cur) (or (:owners ready-cur) {})] layer)]
                {:value value :effective-options eff-opts :owners owners :error nil :error-rank nil})
              (catch Throwable cause
                (if (recoverable-throwable? cause)
                  {:value (:value ready-cur) :effective-options (:effective-options ready-cur)
                   :owners (or (:owners ready-cur) {})
                   :error cause :error-rank rank}
                  (throw cause))))]
        (assoc slot :layers next-layers :ranks next-ranks :max-rank next-max :computed next-computed))
      ;; Non-tail insert or dirty/errored slot: defer single full replay until quiescence.
      (assoc slot :layers next-layers :ranks next-ranks :max-rank next-max
             :computed (delay (recompute-slot-result name base options next-layers))))))

(defn- remove-layer-from-slot [name {:keys [base options layers ranks max-rank computed] :as slot} layer-id]
  (let [removed (get layers layer-id)
        next-layers (dissoc layers layer-id)
        next-ranks (if (and removed ranks) (remove-rank ranks (layer-rank removed)) ranks)
        next-max (cond
                   (empty? next-layers) nil
                   (and removed (= (layer-rank removed) max-rank))
                   (max-rank-of next-ranks next-layers)
                   :else max-rank)
        ready-cur (when (or (not (delay? computed)) (realized? computed))
                    (if (delay? computed) @computed computed))]
    (cond
      (empty? next-layers)
      (assoc slot :layers next-layers :ranks (sorted-map) :max-rank nil
             :computed {:value base :effective-options options :owners (init-owners options base)
                        :error nil :error-rank nil})

      ;; O(|layer keys|) incremental removal for healthy :disjoint slots with default :accepts?.
      ;; All remaining layers have pairwise-disjoint keys and already passed :entry-accepts?.
      (and (= :disjoint (:ownership options))
           (identical? (:accepts? options) (:accepts? defaults))
           removed
           ready-cur
           (nil? (:error ready-cur))
           (contains? #{:assoc-unique :merge-unique} (:kind removed)))
      (let [ks (if (= :assoc-unique (:kind removed))
                 [(:key removed)]
                 (keys (:values removed)))
            next-val (reduce dissoc (:value ready-cur) ks)
            next-owners (reduce dissoc (:owners ready-cur) ks)]
        (assoc slot :layers next-layers :ranks next-ranks :max-rank next-max
               :computed {:value next-val
                          :effective-options (:effective-options ready-cur)
                          :owners next-owners
                          :error nil :error-rank nil}))

      :else
      (assoc slot :layers next-layers :ranks next-ranks :max-rank next-max
             :computed (delay (recompute-slot-result name base options next-layers))))))

(defn- layer-op
  "Pure cordis.core :operate callback for adding a reversible layer to a slot.
  Declines only on an unmodifiable slot; predicate/transform validation is checked
  after quiescence so multi-handle reloads restore all replacement layers first."
  [name layer]
  (let [layer-id (:id layer)]
    (fn [slot]
      (when-not (:unmodifiable (:options slot))
        [(add-layer-to-slot name slot layer)
         (fn [cur-slot] (remove-layer-from-slot name cur-slot layer-id))
         :ok]))))

(defn- diagnose-op-failure [slot name layer]
  (when (:unmodifiable (:options slot))
    (fail "Entrypoint is unmodifiable" {:name name}))
  (let [res (slot-result (add-layer-to-slot name slot layer))]
    (when-let [err (:error res)]
      (throw err))))

;; ---- Kernel inspection helpers (derived directly from cordis.core cut) ----

(defn- active-providers [cut]
  (reduce-kv (fn [providers actor {:keys [phase table]}]
               (if (= :active phase)
                 (reduce-kv (fn [m k _] (assoc m k actor)) providers table)
                 providers))
             {} (:fibers cut)))

(defn- reserved-providers [cut]
  (reduce-kv (fn [providers actor {:keys [component]}]
               (reduce (fn [m k] (assoc m k actor)) providers (:provides component)))
             {} (:fibers cut)))

(defn- reserved-names
  "All entrypoint names reserved by resident fibers OR by live handles whose
  child fibers have not yet been instantiated."
  [{:keys [cut handles owned-names]}]
  (let [prov (or (:provided cut) (set (keys (reserved-providers cut))))]
    (if owned-names
      (into prov owned-names)
      (into prov (mapcat (comp keys :owned-decls val)) handles))))

(defn- find-active-slot-in-cut [cut name]
  (some (fn [[actor {:keys [phase table] :as row}]]
          (when (= :active phase)
            (when-let [binding (find table name)]
              [actor row (val binding)])))
        (:fibers cut)))

(defn- find-active-slot
  "O(1) lookup of an active slot using the published :active-providers index."
  [{:keys [cut active-providers]} name]
  (when-let [actor (get active-providers name)]
    (when-let [row (get-in cut [:fibers actor])]
      (when-let [binding (find (:table row) name)]
        [actor row (val binding)]))))

(defn- reserved-entrypoint? [{:keys [cut handles owned-names]} name]
  (boolean
    (or (if-let [prov (:provided cut)]
          (contains? prov name)
          (some (fn [[_ {:keys [component]}]] (contains? (:provides component) name)) (:fibers cut)))
        (if owned-names
          (contains? owned-names name)
          (some #(contains? (:owned-decls %) name) (vals handles))))))

(defn- entrypoint-owner [{:keys [actor->handle]} actor row]
  (or (get actor->handle actor)
      (when-let [parent (:parent row)]
        (get actor->handle parent))))

(defn binding-value [state name]
  (if-let [[_ _ slot] (find-active-slot state name)]
    (:value (slot-result slot))
    (if (reserved-entrypoint? state name)
      (fail "Entrypoint is not active" {:name name :reason :inactive})
      (fail "Unknown entrypoint" {:name name}))))

(defn list-entrypoints [{:keys [active-providers]}]
  (vec (sort (keys active-providers))))

(defn inspect-entrypoint [state name]
  (if-let [[actor row slot] (find-active-slot state name)]
    (let [{:keys [effective-options]} (slot-result slot)]
      {:name name
       :base (:base slot)
       :options (:options slot)
       :effective-options effective-options
       :owner (entrypoint-owner state actor row)
       :attachments (into [] (comp (map :handle) (distinct)) (ordered-layers (:layers slot)))})
    (if (reserved-entrypoint? state name)
      (fail "Entrypoint is not active" {:name name :reason :inactive})
      (fail "Unknown entrypoint" {:name name}))))

(defn list-fibers [{:keys [cut active-providers handles actor->handle]}]
  (->> (:fibers cut)
       (map (fn [[actor {:keys [component parent birth retired? phase view table]}]]
              (let [handle (get actor->handle actor)
                    owner-handle (or handle (when parent (get actor->handle parent)))
                    info (get handles owner-handle)
                    requires (:requires component)
                    missing (into #{} (remove active-providers) requires)]
                {:actor actor
                 :phase phase
                 :retired? retired?
                 :birth birth
                 :parent parent
                 :requires requires
                 :provides (:provides component)
                 :targets (:target-keys info)
                 :owned-decls (set (keys (:owned-decls info)))
                 :missing missing
                 :view view
                 :bound (set (keys table))
                 :source-id (:source-id info)
                 :handle handle})))
       (sort-by (comp str :actor))
       vec))

;; ---- Monotonic stage compiler & unreachable stage reclamation ----

(defn- fresh-seq [state]
  (let [n (inc (:seq state))]
    [(assoc state :seq n) n]))

(defn- fresh-actor [state prefix]
  (let [[state n] (fresh-seq state)]
    [state (keyword "cordis.fiber" (str prefix "-" n))]))

(defn- compile-stages*
  "Compile a sequence of stage specs [{:action ... :draw ... :op-spec ...}]
  into monotonic program labels. Returns [state entry-label labels]."
  [state stages]
  (let [stages (if (seq stages) (vec stages) [{:action [:unit]}])
        [state labels]
        (reduce (fn [[st acc] _]
                  (let [[st n] (fresh-seq st)]
                    [st (conj acc (keyword "cordis.stage" (str "s-" n)))]))
                [state []] stages)
        next-labels (conj (subvec labels 1) nil)]
    [(reduce (fn [st [label next-label {:keys [action draw op-spec]}]]
               (cond-> (assoc-in st [:program label]
                                 (cond-> {:action action} next-label (assoc :next next-label)))
                 draw (assoc-in [:draws label] draw)
                 op-spec (assoc-in [:op-specs label] op-spec)))
             state
             (map vector labels next-labels stages))
     (first labels)
     labels]))

(defn- compile-stages
  "Compile a sequence of stage specs [{:action ... :draw ... :op-spec ...}]
  into monotonic program labels. Empty sequences compile to a single [:unit]."
  [state stages]
  (let [[st entry _] (compile-stages* state stages)]
    [st entry]))

(defn- reachable-labels [{:keys [cut program]}]
  (let [seeds (into #{}
                    (mapcat (fn [[_ {:keys [pc component]}]]
                              (cond-> [(:entry component)]
                                pc (conj pc))))
                    (:fibers cut))]
    (loop [queue (vec seeds) seen seeds]
      (if-let [label (peek queue)]
        (let [{:keys [action next]} (get program label)
              child-entry (when (and (vector? action) (= :instantiate (first action)))
                            (:entry (second action)))
              more (keep #(when (and (keyword? %) (not (contains? seen %))) %) [next child-entry])]
          (recur (into (pop queue) more) (into seen more)))
        seen))))

(defn- gc-stages
  "Reclaim compiled stages that no resident fiber can ever execute. Because stage
  labels are strictly monotonic and never reused, any finite run remains
  observationally identical to running over the fixed union program."
  [state]
  (let [keep? (reachable-labels state)
        prune (fn [m] (select-keys m (filter keep? (keys m))))]
    (-> state
        (update :program prune)
        (update :draws prune)
        (update :op-specs prune))))

;; ---- Kernel stepping & quiescence scheduler ----

(defn- target-satisfied? [fibers row view]
  (and (not (:retired? row))
       (every? (fn [k]
                 (when-let [provider (get fibers (get view k))]
                   (and (= :active (:phase provider))
                        (contains? (:table provider) k))))
               (:requires (:component row)))))

(defn- relied-actors-set
  "Return the set of actors relied upon by at least one distinct consumer fiber."
  [fibers]
  (reduce-kv (fn [acc consumer {:keys [view component]}]
               (if view
                 (reduce (fn [s k]
                           (let [prov (get view k)]
                             (if (and prov (not= prov consumer))
                               (conj s prov)
                               s)))
                         acc
                         (:requires component))
                 acc))
             #{}
             fibers))

(defn- parent-actors-set
  "Return the set of actors that currently have at least one resident child fiber."
  [fibers]
  (reduce-kv (fn [acc _ {:keys [parent]}]
               (if parent (conj acc parent) acc))
             #{}
             fibers))

(defn- resolve-view [providers component]
  (let [requires (:requires component)]
    (when (every? #(contains? providers %) requires)
      (select-keys providers requires))))

(defn- step-kernel
  ([state command] (step-kernel state command nil))
  ([{:keys [cut program] :as state} command on-disabled]
   (if-let [next-cut (core/step program cut command)]
     (assoc state :cut next-cut)
     (do
       (when on-disabled (on-disabled state command))
       (fail "Disabled kernel transition" {:command command})))))

(defn- diagnose-landing-failure [{:keys [cut op-specs]} [_ actor]]
  (let [row (get-in cut [:fibers actor])
        pc (:pc row)]
    (when-let [{:keys [target layer]} (get op-specs pc)]
      (when-let [[_ _ slot] (find-active-slot-in-cut cut target)]
        (diagnose-op-failure slot target layer)))))

(defn- str-cmp [a b] (compare (str a) (str b)))

(defn- add-waiter [waiters actor reqs]
  (reduce (fn [w k] (update w k (fn [s] (conj (or s #{}) actor))))
          waiters reqs))

(defn- remove-waiter [waiters actor reqs]
  (reduce (fn [w k]
            (let [s (disj (get w k) actor)]
              (if (seq s) (assoc w k s) (dissoc w k))))
          waiters reqs))

(defn- build-waiter-index [fibers]
  (reduce-kv (fn [w a row]
               (if (and (= :inactive (:phase row)) (not (:retired? row)))
                 (add-waiter w a (:requires (:component row)))
                 w))
             {} fibers))

(defn- classify-teardown-actor [cut q a]
  (let [fibers (:fibers cut)]
    (if-let [row (get fibers a)]
      (case (:phase row)
        :active (if (target-satisfied? fibers row (:view row))
                  q
                  (update q 0 conj a))
        :reloading (if (target-satisfied? fibers row (:view row))
                     q
                     (update q 1 conj a))
        :unloading (if (contains? (:relied-by cut) a)
                     q
                     (update q 2 conj a))
        :inactive (if (and (:retired? row)
                           (empty? (:table row))
                           (not (contains? (:children cut) a)))
                    (update q 3 conj a)
                    q)
        q)
      q)))

(defn- quiesce-teardown* [state seed-actors]
  (let [cut0 (:cut state)
        fibers0 (:fibers cut0)
        empty-q [(sorted-set-by str-cmp) (sorted-set-by str-cmp)
                 (sorted-set-by str-cmp) (sorted-set-by str-cmp)]
        init-q (if seed-actors
                 (reduce (fn [q a] (classify-teardown-actor cut0 q a)) empty-q seed-actors)
                 (reduce-kv (fn [q a _] (classify-teardown-actor cut0 q a)) empty-q fibers0))]
    (loop [st state
           [q-leave q-divert q-unload q-remove] init-q
           dirty-slots #{}
           removed? false]
      (cond
        (seq q-leave)
        (let [a (first q-leave)
              q-leave' (disj q-leave a)
              row (get-in st [:cut :fibers a])]
          (if (and row (= :active (:phase row))
                   (not (target-satisfied? (get-in st [:cut :fibers]) row (:view row))))
            (let [st' (-> (step-kernel st [:leave a])
                          (update :active-providers #(reduce dissoc % (keys (:table row)))))
                  cut' (:cut st')
                  q1 (classify-teardown-actor cut' [q-leave' q-divert q-unload q-remove] a)
                  q2 (reduce (fn [q c] (classify-teardown-actor cut' q c))
                             q1 (get (:relied-by cut') a))]
              (recur st' q2 dirty-slots removed?))
            (recur st [q-leave' q-divert q-unload q-remove] dirty-slots removed?)))

        (seq q-divert)
        (let [a (first q-divert)
              q-divert' (disj q-divert a)
              row (get-in st [:cut :fibers a])]
          (if (and row (= :reloading (:phase row))
                   (not (target-satisfied? (get-in st [:cut :fibers]) row (:view row))))
            (let [st' (step-kernel st [:divert a])
                  cut' (:cut st')
                  q1 (classify-teardown-actor cut' [q-leave q-divert' q-unload q-remove] a)]
              (recur st' q1 dirty-slots removed?))
            (recur st [q-leave q-divert' q-unload q-remove] dirty-slots removed?)))

        (seq q-unload)
        (let [a (first q-unload)
              q-unload' (disj q-unload a)
              cut (:cut st)
              row (get (:fibers cut) a)]
          (if (and row (= :unloading (:phase row))
                   (not (contains? (:relied-by cut) a)))
            (let [view (:view row)
                  reqs (:requires (:component row))
                  stack (:stack row)
                  st' (step-kernel st [:unload a])
                  cut' (:cut st')
                  row' (get (:fibers cut') a)
                  st' (if (and (:inactive-waiters st') row' (not (:retired? row')))
                        (update st' :inactive-waiters add-waiter a reqs)
                        st')
                  dirty' (reduce (fn [ds [_ [op owner k _]]]
                                   (if (= :operate op) (conj ds [owner k]) ds))
                                 dirty-slots stack)
                  q1 (classify-teardown-actor cut' [q-leave q-divert q-unload' q-remove] a)
                  q2 (reduce (fn [q k]
                               (let [p (get view k)]
                                 (if (and p (not= p a))
                                   (classify-teardown-actor cut' q p)
                                   q)))
                             q1 reqs)
                  q3 (reduce (fn [q [_ [op owner _ _]]]
                               (if (= :retire op)
                                 (classify-teardown-actor cut' q owner)
                                 q))
                             q2 stack)]
              (recur st' q3 dirty' removed?))
            (recur st [q-leave q-divert q-unload' q-remove] dirty-slots removed?)))

        (seq q-remove)
        (let [a (first q-remove)
              q-remove' (disj q-remove a)
              cut (:cut st)
              row (get (:fibers cut) a)]
          (if (and row (:retired? row) (= :inactive (:phase row))
                   (empty? (:table row)) (not (contains? (:children cut) a)))
            (let [parent (:parent row)
                  reqs (:requires (:component row))
                  st' (step-kernel st [:remove a])
                  st' (if (:inactive-waiters st')
                        (update st' :inactive-waiters remove-waiter a reqs)
                        st')
                  cut' (:cut st')
                  q1 (if parent
                       (classify-teardown-actor cut' [q-leave q-divert q-unload q-remove'] parent)
                       [q-leave q-divert q-unload q-remove'])]
              (recur st' q1 dirty-slots true))
            (recur st [q-leave q-divert q-unload q-remove'] dirty-slots removed?)))

        :else
        [st dirty-slots removed?]))))

(defn- quiesce-teardown [state]
  (let [hints (:quiesce-hints state)
        seed-actors (:retired hints)
        [st dirty removed?] (quiesce-teardown* state seed-actors)]
    (if hints
      (assoc st :quiesce-td-dirty dirty :quiesce-td-removed? removed?)
      st)))

(defn- fiber-order [{:keys [cut handles actor->handle]} actor]
  (if-let [handle (get actor->handle actor)]
    [(get-in handles [handle :order] Long/MAX_VALUE) -1]
    (if-let [parent (get-in cut [:fibers actor :parent])]
      (let [handle (get actor->handle parent)
            info (get handles handle)]
        [(or (:order info) Long/MAX_VALUE)
         (get-in info [:child-ranks actor] Long/MAX_VALUE)])
      [Long/MAX_VALUE Long/MAX_VALUE])))

(defn- step-reloading-actor [{:keys [cut program draws] :as st} actor]
  (let [pc (:pc (get-in cut [:fibers actor]))
        rule (if (some? (:next (get program pc))) :iter :finish)
        draw (get draws pc)]
    (step-kernel st (if draw [rule actor draw] [rule actor]) diagnose-landing-failure)))

(defn- drive-reloading-actor
  "Drive a sole :reloading actor to completion, recording touched slots and any instantiated children."
  [st actor providers dirty-slots]
  (loop [cur st
         ds dirty-slots
         children []]
    (let [row (get-in cur [:cut :fibers actor])]
      (if (= :reloading (:phase row))
        (let [pc (:pc row)
              {:keys [action next]} (get (:program cur) pc)
              draw (get (:draws cur) pc)
              rule (if (some? next) :iter :finish)
              cur' (step-kernel cur (if draw [rule actor draw] [rule actor]) diagnose-landing-failure)
              op (when (vector? action) (first action))
              ds' (case op
                    :provide (conj ds [actor (second action)])
                    :operate (let [k (second action)
                                   owner (if (contains? (:provides (:component row)) k)
                                           actor
                                           (get providers k))]
                               (if owner (conj ds [owner k]) ds))
                    ds)
              children' (if (and (= :instantiate op) draw) (conj children draw) children)]
          (recur cur' ds' children'))
        [cur ds children]))))

(defn- quiesce-activate* [state seed-actors]
  ;; Finish any pre-existing :reloading fibers in lexical order first.
  (let [[st0 dirty0 pre-children]
        (if seed-actors
          [state #{} []]
          (loop [st state ds #{} ch []]
            (if-let [actor (first (sort-by str (keep (fn [[a r]] (when (= :reloading (:phase r)) a))
                                                     (:fibers (:cut st)))))]
              (let [pc (:pc (get-in st [:cut :fibers actor]))
                    action (:action (get (:program st) pc))
                    draw (get (:draws st) pc)
                    st' (step-reloading-actor st actor)
                    ch' (if (and (vector? action) (= :instantiate (first action)) draw) (conj ch draw) ch)]
                (recur st' ds ch'))
              [st ds ch])))
        providers0 (if seed-actors
                     (:active-providers st0)
                     (active-providers (:cut st0)))
        waiters0 (if (and seed-actors (:inactive-waiters st0))
                   (:inactive-waiters st0)
                   (build-waiter-index (:fibers (:cut st0))))
        fibers0 (:fibers (:cut st0))
        enqueue-if-ready (fn [st providers ready a]
                           (if-let [row (get (:fibers (:cut st)) a)]
                             (if (and (= :inactive (:phase row)) (not (:retired? row)))
                               (if-let [view (resolve-view providers (:component row))]
                                 (assoc ready [(fiber-order st a) (str a)] [a view])
                                 ready)
                               ready)
                             ready))
        init-ready (if seed-actors
                     (reduce (fn [r a] (enqueue-if-ready st0 providers0 r a))
                             (sorted-map) (concat seed-actors pre-children))
                     (reduce-kv (fn [r a _] (enqueue-if-ready st0 providers0 r a))
                                (sorted-map) fibers0))
        init-waiters (if seed-actors
                       (reduce (fn [w a]
                                 (if-let [row (get fibers0 a)]
                                   (if (and (= :inactive (:phase row)) (not (:retired? row)))
                                     (add-waiter w a (:requires (:component row)))
                                     w)
                                   w))
                               waiters0 (concat seed-actors pre-children))
                       waiters0)]
    (loop [st st0
           providers providers0
           waiters init-waiters
           ready init-ready
           dirty dirty0]
      (if-let [entry (first ready)]
        (let [k-ord (key entry)
              [actor view] (val entry)
              ready' (dissoc ready k-ord)
              row0 (get-in st [:cut :fibers actor])]
          (if (and row0 (= :inactive (:phase row0)) (not (:retired? row0)))
            (let [waiters1 (remove-waiter waiters actor (:requires (:component row0)))
                  begun (step-kernel st [:begin actor view])
                  [next-st dirty' new-children] (drive-reloading-actor begun actor providers dirty)
                  row (get-in next-st [:cut :fibers actor])
                  new-keys (when (= :active (:phase row)) (keys (:table row)))
                  next-providers (if new-keys
                                   (reduce (fn [m k] (assoc m k actor)) providers new-keys)
                                   providers)
                  waiters2 (reduce (fn [w ch]
                                     (if-let [crow (get-in next-st [:cut :fibers ch])]
                                       (if (and (= :inactive (:phase crow)) (not (:retired? crow)))
                                         (add-waiter w ch (:requires (:component crow)))
                                         w)
                                       w))
                                   waiters1 new-children)
                  ready1 (reduce (fn [r ch] (enqueue-if-ready next-st next-providers r ch))
                                 ready' new-children)
                  ready2 (if new-keys
                           (reduce (fn [r k]
                                     (reduce (fn [r2 w-actor]
                                               (enqueue-if-ready next-st next-providers r2 w-actor))
                                             r (get waiters2 k)))
                                   ready1 new-keys)
                           ready1)]
              (recur next-st next-providers waiters2 ready2 dirty'))
            (recur st providers waiters ready' dirty)))
        [(assoc st :active-providers providers :inactive-waiters waiters) dirty]))))

(defn- quiesce-activate [state]
  (let [hints (:quiesce-hints state)
        seed-actors (when hints (or (:inserted hints) []))
        [st dirty] (quiesce-activate* state seed-actors)]
    (if hints
      (assoc st :quiesce-act-dirty dirty)
      st)))

(defn- check-slot-error! [name slot deferred-min-ranks]
  (let [{:keys [error error-rank]} (slot-result slot)]
    (when error
      (if (= :disjoint (:ownership (:options slot)))
        ;; Disjoint-slot errors are permanent/monotone: never defer!
        (throw error)
        (let [min-rank (get deferred-min-ranks name)]
          (when-not (and min-rank error-rank (neg? (compare min-rank error-rank)))
            (throw error)))))))

(defn- check-slot-errors!
  ([state] (check-slot-errors! state {}))
  ([{:keys [cut]} deferred-min-ranks]
   (doseq [[_ {:keys [phase table]}] (:fibers cut)
           :when (= :active phase)
           [name slot] table]
     (check-slot-error! name slot deferred-min-ranks))))

(defn- check-dirty-slot-errors! [{:keys [cut]} dirty-slots]
  (let [fibers (:fibers cut)]
    (doseq [[actor name] dirty-slots]
      (when-let [row (get fibers actor)]
        (when (= :active (:phase row))
          (when-let [binding (find (:table row) name)]
            (check-slot-error! name (val binding) {})))))))

(defn- remove-stages [state labels]
  (if (seq labels)
    (-> state
        (update :program #(reduce dissoc % labels))
        (update :draws #(reduce dissoc % labels))
        (update :op-specs #(reduce dissoc % labels)))
    state))

(defn- quiesce [state]
  (if-let [{:keys [skip-teardown? inserted skip-gc? removed-stages]} (:quiesce-hints state)]
    (let [st1 (if skip-teardown?
                state
                (quiesce-teardown state))
          dirty1 (or (:quiesce-td-dirty st1) #{})
          removed? (boolean (:quiesce-td-removed? st1))
          st2 (if (and (empty? inserted) (not removed?) (empty? dirty1))
                st1
                (quiesce-activate st1))
          dirty2 (or (:quiesce-act-dirty st2) #{})
          st2 (dissoc st2 :quiesce-hints :quiesce-td-dirty :quiesce-td-removed? :quiesce-act-dirty)
          all-dirty (into dirty1 dirty2)]
      (check-dirty-slot-errors! st2 all-dirty)
      (cond
        removed-stages (remove-stages st2 removed-stages)
        (or skip-gc? (not removed?)) st2
        :else (gc-stages st2)))
    (let [st1 (quiesce-teardown state)
          st2 (quiesce-activate st1)]
      (check-slot-errors! st2)
      (let [st3 (gc-stages st2)]
        (assoc st3 :active-providers (active-providers (:cut st3)))))))

;; ---- Root entrypoint registration ----

(def ^:private host-reserved-entrypoints #{:cordis/resources})

(defn- register-internal [state owner name base options]
  (when owner
    (fail "Use plugin :provides or :install for owned entrypoints" {:name name}))
  (when-not (keyword? name) (fail "Expected an entrypoint keyword" {:name name}))
  (when (reserved-entrypoint? state name)
    (fail "Duplicate entrypoint" {:name name}))
  (let [opts (options-for options)
        slot (make-slot name base opts)
        [state actor] (fresh-actor state "entry")
        [state entry-label] (compile-stages state [{:action [:provide name slot]}])
        comp (core/component #{} #{name} entry-label)]
    (-> state
        (step-kernel [:insert actor comp])
        (assoc :quiesce-hints {:skip-teardown? true :inserted [actor] :skip-gc? true})
        quiesce)))

(defn register [state owner name base options]
  (when (contains? host-reserved-entrypoints name)
    (fail "Entrypoint name is reserved for the host" {:name name :reason :reserved-entrypoint}))
  (register-internal state owner name base options))

(defn ensure-resources-slot
  "Ensure the host-owned :cordis/resources disjoint slot is registered in the
  kernel when any plugin declares :resources."
  [state]
  (if (reserved-entrypoint? state :cordis/resources)
    state
    (register-internal state nil :cordis/resources {} {:ownership :disjoint})))

(defn desired-resources
  "Read the active desired resource specification map from :cordis/resources,
  or {} if no :resources-declaring plugins are active."
  [state]
  (if (contains? (:active-providers state) :cordis/resources)
    (or (binding-value state :cordis/resources) {})
    {}))

;; ---- Plugin validation & descriptor normalization ----

(def ^:private child-plugin-keys
  #{:requires :provides :options :extends :resources})

(def ^:private plugin-keys
  (into child-plugin-keys #{:target :transform :install :replace-accepts? :children}))

(defn- validate-extension [target spec]
  (when-not (keyword? target)
    (fail "Expected an extension target entrypoint keyword" {:target target}))
  (when-not (and (map? spec) (every? keyword? (keys spec)))
    (fail "Invalid extension specification" {:target target :spec spec}))
  (let [ops (select-keys spec [:assoc :merge :merge-defaults :conj :transform :assoc-unique :merge-unique])]
    (when-not (= 1 (count ops))
      (fail "Extension must declare exactly one operation (:assoc, :merge, :merge-defaults, :conj, :transform, :assoc-unique, or :merge-unique)"
            {:target target :spec spec}))
    (let [[op arg] (first ops)]
      (case op
        (:assoc :assoc-unique)
        (do (check-fields spec #{op})
            (when-not (and (vector? arg) (= 2 (count arg)))
              (fail (str "Expected [key value] vector for " op " extension") {:target target op arg})))
        (:merge :merge-defaults)
        (do (check-fields spec #{op})
            (when-not (map? arg)
              (fail (str "Expected a map for " op " extension") {:target target op arg})))
        :merge-unique (do (check-fields spec #{:merge-unique})
                          (when (or (not (map? arg)) (instance? clojure.lang.Sorted arg))
                            (fail "Expected a plain persistent map for :merge-unique extension"
                                  {:target target :merge-unique arg :reason :sorted-map-forbidden})))
        :conj (check-fields spec #{:conj})
        :transform (do (check-fields spec #{:transform :replace-accepts?})
                       (when-not (ifn? arg)
                         (fail "Invalid plugin callback" {:target target}))
                       (when-not (or (nil? (:replace-accepts? spec)) (ifn? (:replace-accepts? spec)))
                         (fail "Invalid plugin callback" {:target target})))))))

(defn- validate-resources-field [resources]
  (when (or (not (map? resources)) (instance? clojure.lang.Sorted resources))
    (fail "Expected :resources to be a plain persistent map of keyword -> resource spec"
          {:resources resources :reason :sorted-map-forbidden}))
  (doseq [[k v] resources]
    (when-not (keyword? k)
      (fail "Expected resource ID to be a keyword" {:resource-id k}))
    (when (or (not (map? v)) (instance? clojure.lang.Sorted v))
      (fail "Expected resource spec to be a plain persistent map" {:resource-id k :spec v}))
    (when (contains? v :depends-on)
      (let [deps (:depends-on v)]
        (when-not (or (nil? deps) (and (coll? deps) (not (map? deps)) (every? keyword? deps)))
          (fail "Expected :depends-on to be a collection of resource keywords"
                {:resource-id k :depends-on deps}))))))

(defn- validate-declarative-fields [spec]
  (let [{:keys [requires provides options extends resources]} spec]
    (when (contains? spec :requires)
      (when-not (and (set? requires) (every? keyword? requires))
        (fail "Expected :requires to be a set of entrypoint keywords" {:requires requires})))
    (when (contains? spec :provides)
      (when-not (and (map? provides) (every? keyword? (keys provides)))
        (fail "Expected :provides to map entrypoint keywords to values" {:provides provides}))
      (doseq [k (keys provides)]
        (when (contains? host-reserved-entrypoints k)
          (fail "Entrypoint name is reserved for the host" {:name k :reason :reserved-entrypoint}))))
    (when (contains? spec :options)
      (when-not (and (map? options) (every? keyword? (keys options)))
        (fail "Expected :options to map provided entrypoint keywords to option maps" {:options options}))
      (doseq [[k opts] options]
        (when-not (contains? provides k)
          (fail "Options declared for unprovided entrypoint" {:name k}))
        (options-for opts)))
    (when (contains? spec :extends)
      (when-not (map? extends)
        (fail "Expected :extends to map target keywords to extension specs" {:extends extends}))
      (doseq [[t ext] extends]
        (when (contains? host-reserved-entrypoints t)
          (fail "Plugins cannot directly extend host-reserved entrypoint; use :resources"
                {:target t :reason :reserved-entrypoint}))
        (validate-extension t ext)))
    (when (contains? spec :resources)
      (validate-resources-field resources))))

(defn- validate-child-plugin
  ([child] (validate-child-plugin child nil))
  ([child overridable-target]
   (check-fields child child-plugin-keys)
   (validate-declarative-fields child)
   (when-not (or (contains? child :provides) (contains? child :extends) (contains? child :resources))
     (fail "Child plugin must declare :provides, :extends, or :resources" {:child child}))
   (let [prov-keys (set (keys (:provides child)))
         req-keys (cond-> (into (or (:requires child) #{}) (keys (:extends child)))
                    (seq (:resources child)) (conj :cordis/resources)
                    (and overridable-target (contains? (:extends child) overridable-target))
                    (disj overridable-target))]
     (when-let [self-dep (some prov-keys req-keys)]
       (fail "Plugin cannot require an entrypoint it provides" {:name self-dep})))
   child))

(defn- check-child-node-cycles!
  "Reject closed dependency cycles among a plugin's child fibers given resolved
  [{:provs set :reqs set}] nodes."
  [nodes]
  (when (> (count nodes) 1)
    (let [provider-of (into {} (for [[idx {:keys [provs]}] (map-indexed vector nodes)
                                     k provs]
                                 [k idx]))
          edges (mapv (fn [{:keys [reqs]}]
                        (into [] (distinct) (keep provider-of reqs)))
                      nodes)]
      (letfn [(dfs [idx visiting visited]
                (cond
                  (contains? visiting idx)
                  (fail "Cyclic dependency among plugin child fibers"
                        {:provides (:provs (nth nodes idx))})
                  (contains? visited idx)
                  visited
                  :else
                  (let [visiting' (conj visiting idx)
                        visited' (reduce (fn [vis nxt] (dfs nxt visiting' vis))
                                         visited
                                         (nth edges idx))]
                    (conj visited' idx))))]
        (reduce (fn [vis idx] (dfs idx #{} vis)) #{} (range (count nodes)))))))

(defn- transform-target-plugin? [plugin]
  (or (contains? plugin :transform)
      (contains? plugin :replace-accepts?)))

(defn- declarative-target-plugin? [plugin]
  (and (contains? plugin :target)
       (not (transform-target-plugin? plugin))))

(defn- validate-plugin [plugin]
  (check-fields plugin plugin-keys)
  (validate-declarative-fields plugin)
  (let [{:keys [target transform install replace-accepts? requires provides extends children]} plugin
        has-transform-target? (transform-target-plugin? plugin)
        has-decl-target? (declarative-target-plugin? plugin)
        overridable-target (when (and (contains? plugin :target) (keyword? target)) target)]
    (when (and (contains? plugin :target) (contains? host-reserved-entrypoints target))
      (fail "Plugins cannot target host-reserved entrypoint; use :resources"
            {:target target :reason :reserved-entrypoint}))
    (when has-transform-target?
      (when-not (keyword? target)
        (fail "Expected a target entrypoint keyword" {:target target}))
      (when-not (and (ifn? transform)
                     (or (nil? replace-accepts?) (ifn? replace-accepts?)))
        (fail "Invalid plugin callback" {:target target})))
    (when (and (contains? plugin :install) (not (ifn? install)))
      (fail "Invalid plugin callback" {:target target}))
    (when (contains? plugin :children)
      (when-not (and (vector? children) (every? map? children))
        (fail "Expected :children to be a vector of child plugin descriptors" {:children children}))
      (run! #(validate-child-plugin % overridable-target) children))
    (when has-decl-target?
      (when-not (keyword? target)
        (fail "Expected a target entrypoint keyword" {:target target}))
      (when-not (or (contains? extends target)
                    (some #(contains? (:extends %) target) children))
        (fail "Invalid plugin callback" {:target target})))
    (when (and has-transform-target? (contains? extends target))
      (fail "Duplicate extension on target entrypoint" {:target target}))
    (when-not (or has-transform-target? has-decl-target? (contains? plugin :provides)
                  (contains? plugin :extends) (contains? plugin :install) (contains? plugin :children)
                  (contains? plugin :resources))
      (fail "Plugin must declare :target, :provides, :extends, :install, :children, or :resources" {:plugin plugin}))
    ;; Reject duplicate :provides across parent and children before checking child cycles.
    ;; Note: fixed (non-overridable) requirements and non-overridable child cycles are
    ;; checked here; resolved target dependencies and effective child cycles are checked
    ;; after placement resolution in attach/reload.
    (let [all-prov-keys
          (reduce (fn [seen child]
                    (reduce (fn [acc k]
                              (when (contains? acc k)
                                (fail "Duplicate entrypoint" {:name k}))
                              (conj acc k))
                            seen (keys (:provides child))))
                  (set (keys provides))
                  children)
          fixed-reqs (cond-> (into (or requires #{}) (keys extends))
                       has-decl-target? (disj target))]
      (when-let [self-dep (some all-prov-keys fixed-reqs)]
        (fail "Plugin cannot require an entrypoint it provides" {:name self-dep})))
    (when (> (count children) 1)
      (check-child-node-cycles!
        (mapv (fn [child]
                {:provs (set (keys (:provides child)))
                 :reqs (cond-> (into (or (:requires child) #{}) (keys (:extends child)))
                         (and overridable-target (contains? (:extends child) overridable-target))
                         (disj overridable-target))})
              children))))
  plugin)

(defn plugin-gen-ns
  "Return the temporary JVM generation namespace symbol attached to a plugin
  descriptor via `:cordis/gen-ns` metadata, if any."
  [plugin]
  (when (instance? clojure.lang.IObj plugin)
    (:cordis/gen-ns (meta plugin))))

(defn file-plugin
  "Carry the logical file ID to attachment as metadata on the validated descriptor."
  [id descriptor]
  (vary-meta (validate-plugin descriptor) assoc :cordis/source-id id))

(defn- legacy-target-plugin? [plugin]
  (and (contains? plugin :target)
       (not (contains? plugin :requires))
       (not (contains? plugin :provides))
       (not (contains? plugin :extends))
       (not (contains? plugin :children))))

;; ---- Staging legacy :install callbacks ----

(defn- run-installer-staged
  "Run an :install callback synchronously on the current thread and collect
  validated owned entrypoint declarations [{:name k :base v :options opts}].
  All mutable state and validation callbacks live inside a single scope holder
  cleared in finally so an escaped registrar closure retains no prior snapshots."
  ([install reserved pending-renewals]
   (run-installer-staged install reserved pending-renewals #{} nil))
  ([install reserved pending-renewals forbidden validate-entry!]
   (if-not install
     [[] pending-renewals]
     (let [scope (volatile! {:staged []
                             :claimed #{}
                             :pending pending-renewals
                             :permitted-thread (Thread/currentThread)
                             :reserved reserved
                             :forbidden forbidden
                             :validate-entry! validate-entry!})]
       (letfn [(register!
                 ([name base] (register! name base {}))
                 ([name base options]
                  (let [thread (Thread/currentThread)
                        s @scope]
                    (when-not (and s (identical? thread (:permitted-thread s)))
                      (fail "Registrar is outside its installation scope" {:name name}))
                    (vswap! scope assoc :permitted-thread nil)
                    (try
                      (when-not (keyword? name)
                        (fail "Expected an entrypoint keyword" {:name name}))
                      (when (contains? host-reserved-entrypoints name)
                        (fail "Entrypoint name is reserved for the host" {:name name :reason :reserved-entrypoint}))
                      (when (contains? (:forbidden s) name)
                        (fail "Plugin cannot require an entrypoint it provides" {:name name}))
                      (let [renewing? (contains? (:pending s) name)]
                        (when (or (contains? (:claimed s) name)
                                  (and (not renewing?) (contains? (:reserved s) name)))
                          (fail "Duplicate entrypoint" {:name name}))
                        (let [opts (options-for options)
                              _ (accepted name opts base)
                              _ (when-let [validate! (:validate-entry! s)]
                                  (validate! (:staged s) renewing? name base opts))]
                          (vswap! scope (fn [cur]
                                          (let [cur (update cur :claimed conj name)
                                                cur (if renewing? (update cur :pending disj name) cur)]
                                            (update cur :staged conj {:name name :base base :options opts}))))
                          name))
                      (finally
                        (when @scope
                          (vswap! scope assoc :permitted-thread thread)))))))]
         (try
           (install register!)
           (let [{:keys [staged pending]} @scope]
             [staged pending])
           (finally
             (vreset! scope nil))))))))

;; ---- Compiling a plugin descriptor into real cordis.core fibers ----

(defn- extension-layer [layer-id handle order child-index spec]
  (let [base {:id layer-id :handle handle :order order :child-index child-index}]
    (cond
      (contains? spec :assoc)
      (let [[k v] (:assoc spec)] (assoc base :kind :assoc :key k :value v))
      (contains? spec :assoc-unique)
      (let [[k v] (:assoc-unique spec)] (assoc base :kind :assoc-unique :key k :value v))
      (contains? spec :merge)
      (assoc base :kind :merge :values (:merge spec))
      (contains? spec :merge-unique)
      (assoc base :kind :merge-unique :values (:merge-unique spec))
      (contains? spec :merge-defaults)
      (assoc base :kind :merge-defaults :values (:merge-defaults spec))
      (contains? spec :conj)
      (assoc base :kind :conj :value (:conj spec))
      :else
      (cond-> (assoc base :kind :transform :transform (:transform spec))
        (contains? spec :replace-accepts?)
        (assoc :has-rewrite? true :replace-accepts? (:replace-accepts? spec))))))

(defn- plugin-uses-resources? [plugin]
  (boolean
    (or (seq (:resources plugin))
        (some #(seq (:resources %)) (:children plugin)))))

(defn- with-resources-ext [exts resources owner-id]
  (if (seq resources)
    ;; Always overwrite :owner with the host-assigned plugin identity so plugins cannot forge :owner.
    (let [tagged (into {} (map (fn [[k v]] [k (assoc v :owner (or owner-id :plugin))])) resources)]
      (assoc exts :cordis/resources {:merge-unique tagged}))
    exts))

(defn- handle-placement [info]
  (if (:has-override? info) {:override (:override info)} {}))

(defn- remap-exts [exts default-target override]
  (if (and default-target override (not= override default-target) (contains? exts default-target))
    (do
      (when (contains? host-reserved-entrypoints override)
        (fail "Plugins cannot override target to host-reserved entrypoint"
              {:target override :reason :reserved-entrypoint}))
      (when (contains? exts override)
        (fail "Duplicate extension on target entrypoint" {:target override}))
      (-> exts (dissoc default-target) (assoc override (get exts default-target))))
    exts))

(defn- remap-reqs [reqs exts default-target override]
  (let [base-reqs (if (and default-target override (not= override default-target)
                           (contains? reqs default-target) (contains? exts default-target))
                    (-> reqs (disj default-target) (conj override))
                    reqs)]
    (into base-reqs (keys (remap-exts exts default-target override)))))

(defn- effective-extends [plugin placement]
  (let [exts (with-resources-ext (or (:extends plugin) {}) (:resources plugin) (:cordis/source-id (meta plugin)))]
    (when (contains? placement :override)
      (when-not (and (contains? plugin :target) (keyword? (:override placement)))
        (fail "Expected a target entrypoint keyword" {:target (:override placement)}))
      (when (contains? host-reserved-entrypoints (:override placement))
        (fail "Plugins cannot override target to host-reserved entrypoint"
              {:target (:override placement) :reason :reserved-entrypoint})))
    (cond
      (transform-target-plugin? plugin)
      (let [target (if (contains? placement :override) (:override placement) (:target plugin))]
        (when-not (keyword? target)
          (fail "Expected a target entrypoint keyword" {:target target}))
        (when (contains? exts target)
          (fail "Duplicate extension on target entrypoint" {:target target}))
        (let [spec (cond-> {:transform (:transform plugin)}
                     (contains? plugin :replace-accepts?)
                     (assoc :replace-accepts? (:replace-accepts? plugin)))]
          (assoc exts target spec)))

      (declarative-target-plugin? plugin)
      (remap-exts exts (:target plugin) (:override placement))

      :else exts)))

(defn- effective-child-extends [plugin child placement]
  (let [exts (with-resources-ext (or (:extends child) {}) (:resources child) (:cordis/source-id (meta plugin)))]
    (if (contains? plugin :target)
      (remap-exts exts (:target plugin) (:override placement))
      exts)))

(defn- effective-child-requires [plugin child placement]
  (let [reqs (or (:requires child) #{})
        exts (with-resources-ext (or (:extends child) {}) (:resources child) (:cordis/source-id (meta plugin)))]
    (if (contains? plugin :target)
      (remap-reqs reqs exts (:target plugin) (:override placement))
      (into reqs (keys exts)))))

(defn- validate-child-reqs! [children child-reqs]
  (when (seq children)
    (let [nodes (mapv (fn [child reqs]
                        (let [provs (set (keys (:provides child)))]
                          (when-let [self-dep (some provs reqs)]
                            (fail "Plugin cannot require an entrypoint it provides" {:name self-dep}))
                          {:provs provs :reqs reqs}))
                      children
                      child-reqs)]
      (check-child-node-cycles! nodes))))

(defn- validate-effective-children!
  "Validate child self-dependencies and intra-descriptor child cycles after
  applying placement overrides."
  [plugin placement]
  (when-let [children (seq (:children plugin))]
    (validate-child-reqs! children (mapv #(effective-child-requires plugin % placement) children))))

(defn- effective-requires [plugin placement]
  (let [exts (with-resources-ext (or (:extends plugin) {}) (:resources plugin) (:cordis/source-id (meta plugin)))]
    (if (declarative-target-plugin? plugin)
      (remap-reqs (or (:requires plugin) #{}) exts (:target plugin) (:override placement))
      (into (or (:requires plugin) #{}) (keys (effective-extends plugin placement))))))

(defn- plugin-declared-provisions [plugin]
  (let [from-spec (fn [{:keys [provides options]}]
                    (map (fn [k]
                           [k {:base (get provides k) :options (options-for (get options k {}))}])
                         (sort (keys provides))))]
    (into {} (concat (from-spec plugin)
                     (mapcat from-spec (:children plugin))))))

(defn plugin-target-keys [plugin placement]
  (into (set (keys (effective-extends plugin placement)))
        (mapcat #(keys (effective-child-extends plugin % placement)))
        (:children plugin)))

(defn- descriptor-fiber-nodes
  "Return per-fiber {:reqs :provs :targets :rank} nodes for a plugin + placement + order,
  keeping parent and each child's requirements strictly separate. A child inherits its
  parent's requirements (since it cannot be instantiated until its parent activates),
  never vice versa. extra-provs includes any :install entrypoint names owned by the parent."
  ([plugin placement order] (descriptor-fiber-nodes plugin placement order nil))
  ([plugin placement order extra-provs]
   (let [p-exts (effective-extends plugin placement)
         p-reqs (effective-requires plugin placement)
         p-provs (into (set (keys (:provides plugin))) extra-provs)
         parent-node {:reqs p-reqs :provs p-provs :targets (set (keys p-exts)) :rank [order -1]}
         child-nodes (vec (map-indexed
                            (fn [idx child]
                              (let [c-exts (effective-child-extends plugin child placement)
                                    c-reqs (effective-child-requires plugin child placement)]
                                {:reqs (into p-reqs c-reqs)
                                 :provs (set (keys (:provides child)))
                                 :targets (set (keys c-exts))
                                 :rank [order idx]}))
                            (:children plugin)))]
     (into [parent-node] child-nodes))))

(defn- all-fiber-nodes [state live-set candidate-specs]
  (let [ext-nodes (into []
                        (mapcat (fn [[h info]]
                                  (when-not (contains? live-set h)
                                    (descriptor-fiber-nodes (:plugin info) (handle-placement info)
                                                            (:order info) (:installed-names info)))))
                        (:handles state))
        cand-nodes (into []
                         (mapcat (fn [[plugin placement order extra-provs]]
                                   (descriptor-fiber-nodes plugin placement order extra-provs)))
                         candidate-specs)]
    (into ext-nodes cand-nodes)))

(defn- deferred-min-ranks
  "Compute a map from entrypoint name to the earliest [order child-index] rank
  of any currently-inactive fiber that could still activate if remaining installers
  supply unresolved keys. Each remaining installer's potential provisions are gated
  on its own parent fiber's requirements in the monotone horn-clause fixpoint, so
  unreachable renewals and closed external cycles can never defer a failing layer."
  [state probe live-handles remaining-installers candidate-specs supplied-keys completed-omitted]
  (let [live-set (set live-handles)
        all-nodes (all-fiber-nodes state live-set candidate-specs)
        active-in-probe (set (keys (active-providers (:cut probe))))
        ;; External reserved keys cannot be supplied by any remaining installer.
        ext-reserved (into (set (for [[actor {:keys [component parent]}] (:fibers (:cut state))
                                      :when (and (nil? parent) (not (contains? live-set (get (:actor->handle state) actor))))
                                      k (:provides component)]
                                  k))
                           (mapcat (fn [[h info]]
                                     (when-not (contains? live-set h)
                                       (keys (:owned-decls info)))))
                           (:handles state))
        all-remaining-old (into #{} (mapcat :old-owned) remaining-installers)
        ;; Brand-new unreserved keys any reachable remaining installer could supply.
        potential-new (into #{}
                            (comp (mapcat :reqs)
                                  (remove active-in-probe)
                                  (remove supplied-keys)
                                  (remove ext-reserved)
                                  (remove completed-omitted)
                                  (remove all-remaining-old))
                            all-nodes)
        ;; Each remaining installer can activate its own unsupplied renewals and
        ;; non-self-required brand-new keys ONLY when its own parent requirements are reachable.
        installer-rules (mapv (fn [{:keys [reqs old-owned]}]
                                (let [own-renewals (into #{}
                                                         (comp (remove supplied-keys)
                                                               (remove reqs))
                                                         old-owned)
                                      own-new (into own-renewals (remove reqs) potential-new)]
                                  {:reqs reqs :provs own-new}))
                              remaining-installers)
        reach-rules (into all-nodes installer-rules)
        ;; Monotone horn-clause fixpoint starting strictly from active-in-probe.
        reachable (loop [known active-in-probe]
                    (let [next-known (reduce (fn [acc {:keys [reqs provs]}]
                                               (if (every? acc reqs) (into acc provs) acc))
                                             known reach-rules)]
                      (if (= next-known known)
                        known
                        (recur next-known))))]
    (reduce (fn [acc {:keys [reqs targets rank]}]
              (if (and (every? reachable reqs)
                       (not (every? active-in-probe reqs)))
                (reduce (fn [m t]
                          (let [prev (get m t)]
                            (if (or (nil? prev) (neg? (compare rank prev)))
                              (assoc m t rank)
                              m)))
                        acc targets)
                acc))
            {} all-nodes)))

(defn- probe-candidate!
  "Simulate candidate activation directly in cordis.core and validate all active
  slots whose failing layer cannot be rescued by an earlier potentially-activating
  layer from remaining installers."
  [base-state state live-handles remaining-installers candidate-specs supplied-keys completed-omitted insert-fn]
  (let [probe (-> base-state insert-fn quiesce-activate)
        deferred (deferred-min-ranks state probe live-handles remaining-installers
                                     candidate-specs supplied-keys completed-omitted)]
    (check-slot-errors! probe deferred)))

(defn- compile-provide-and-operate-stages [handle order child-index provides-map options-map exts id-fn]
  (let [provide-stages
        (mapv (fn [k]
                (let [opts (options-for (get options-map k {}))
                      slot (make-slot k (get provides-map k) opts)]
                  {:action [:provide k slot]}))
              (sort (keys provides-map)))
        operate-stages
        (mapv (fn [target]
                (let [layer (extension-layer (id-fn target) handle order child-index (get exts target))]
                  {:action [:operate target (layer-op target layer)]
                   :op-spec {:target target :layer layer}}))
              (sort (keys exts)))]
    (into provide-stages operate-stages)))

(defn- check-parent-owned-cycle! [req-set owned-keys]
  (when-let [self-dep (some owned-keys req-set)]
    (fail "Plugin cannot require an entrypoint it provides" {:name self-dep})))

(defn- resolve-placement
  "Resolve and validate parent/child extends and requires once for a `(plugin, placement)` pair."
  [plugin placement]
  (let [exts (effective-extends plugin placement)
        children (:children plugin)
        child-exts (mapv #(effective-child-extends plugin % placement) children)
        child-reqs (mapv #(effective-child-requires plugin % placement) children)
        _ (validate-child-reqs! children child-reqs)
        reqs (effective-requires plugin placement)
        target-keys (into (set (keys exts)) (mapcat keys) child-exts)]
    {:exts exts
     :reqs reqs
     :child-exts child-exts
     :child-reqs child-reqs
     :target-keys target-keys}))

(defn- compile-plugin-fiber*
  "Compile a validated plugin + staged :install children + declarative :children
  into a cordis.core Component and program stages.
  Returns [state actor component child-ranks owned-stages]."
  ([state handle order plugin placement installed-decls]
   (compile-plugin-fiber* state handle order plugin placement installed-decls nil))
  ([state handle order plugin placement installed-decls resolved]
   (let [exts (if resolved (:exts resolved) (effective-extends plugin placement))
         req-set (if resolved (:reqs resolved) (effective-requires plugin placement))
         provides-map (or (:provides plugin) {})
         options-map (or (:options plugin) {})
         prov-set (set (keys provides-map))
         all-owned-keys (into (set (keys (plugin-declared-provisions plugin)))
                              (map :name)
                              installed-decls)
         _ (check-parent-owned-cycle! req-set all-owned-keys)
         ;; 1. Parent :provides and :operate stages (structural child-index = -1)
         parent-stages (compile-provide-and-operate-stages
                         handle order -1 provides-map options-map exts (fn [t] [handle t]))
         ;; 2. :instantiate child fibers for every :install-registered entrypoint
         [state install-stages install-ranks owned-stages]
         (reduce (fn [[st acc ranks labels] [idx {:keys [name base options]}]]
                   (let [slot (make-slot name base options)
                         [st child-actor] (fresh-actor st "child")
                         [st child-entry child-labels] (compile-stages* st [{:action [:provide name slot]}])
                         child-comp (core/component #{} #{name} child-entry)]
                     [st (conj acc {:action [:instantiate child-comp] :draw child-actor})
                      (assoc ranks child-actor idx)
                      (into labels child-labels)]))
                 [state [] {} []] (map-indexed vector installed-decls))
         ;; 3. :instantiate child fibers for declarative :children (numeric child-index = 0, 1, ...)
         child-exts-vec (:child-exts resolved)
         child-reqs-vec (:child-reqs resolved)
         [state child-stages child-ranks owned-stages]
         (reduce (fn [[st acc ranks labels] [idx child]]
                   (let [c-exts (if child-exts-vec (nth child-exts-vec idx) (effective-child-extends plugin child placement))
                         c-reqs (if child-reqs-vec (nth child-reqs-vec idx) (effective-child-requires plugin child placement))
                         c-provs (or (:provides child) {})
                         c-opts (or (:options child) {})
                         _ (check-parent-owned-cycle! c-reqs (set (keys c-provs)))
                         c-stages (compile-provide-and-operate-stages
                                    handle order idx c-provs c-opts c-exts
                                    (fn [t] [handle :child idx t]))
                         [st child-actor] (fresh-actor st "sub")
                         [st child-entry child-labels] (compile-stages* st c-stages)
                         child-comp (core/component c-reqs (set (keys c-provs)) child-entry)]
                     [st (conj acc {:action [:instantiate child-comp] :draw child-actor})
                      (assoc ranks child-actor (+ (count installed-decls) idx))
                      (into labels child-labels)]))
                 [state [] install-ranks owned-stages] (map-indexed vector (:children plugin)))
         stages (vec (concat parent-stages install-stages child-stages))
         [state actor] (fresh-actor state "plugin")
         [state entry-label parent-labels] (compile-stages* state stages)
         comp (core/component req-set prov-set entry-label)]
     [state actor comp child-ranks (into owned-stages parent-labels)])))

(defn- compile-plugin-fiber
  "Compile a validated plugin + staged :install children + declarative :children
  into a cordis.core Component and program stages.
  Returns [state actor component child-ranks]."
  ([state handle order plugin placement installed-decls]
   (subvec (compile-plugin-fiber* state handle order plugin placement installed-decls nil) 0 4))
  ([state handle order plugin placement installed-decls resolved]
   (subvec (compile-plugin-fiber* state handle order plugin placement installed-decls resolved) 0 4)))

;; ---- Attach ----

(defn- check-duplicate-provisions! [state provides-keys]
  (doseq [k provides-keys]
    (when (reserved-entrypoint? state k)
      (fail "Duplicate entrypoint" {:name k}))))

(defn- insert-candidate-fiber
  ([state handle order plugin placement installed-decls]
   (insert-candidate-fiber state handle order plugin placement installed-decls nil))
  ([state handle order plugin placement installed-decls resolved]
   (let [[st actor comp child-ranks] (compile-plugin-fiber state handle order plugin placement installed-decls resolved)]
     (-> st
         (assoc-in [:handles handle :actor] actor)
         (assoc-in [:handles handle :order] order)
         (assoc-in [:handles handle :child-ranks] child-ranks)
         (assoc-in [:actor->handle actor] handle)
         (step-kernel [:insert actor comp])))))

(defn- insert-committed-fiber
  ([state handle order plugin placement installed-decls owned-decls base-info]
   (insert-committed-fiber state handle order plugin placement installed-decls owned-decls base-info nil))
  ([state handle order plugin placement installed-decls owned-decls base-info resolved]
   (let [[st actor comp child-ranks owned-stages]
         (compile-plugin-fiber* state handle order plugin placement installed-decls resolved)
         info (assoc base-info
                     :actor actor
                     :order order
                     :child-ranks child-ranks
                     :owned-stages owned-stages
                     :plugin (dissoc plugin :install)
                     :owned-decls owned-decls
                     :installed-names (mapv :name installed-decls)
                     :target-keys (if resolved (:target-keys resolved) (plugin-target-keys plugin placement)))]
     (-> st
         (assoc-in [:handles handle] info)
         (assoc-in [:actor->handle actor] handle)
         (update :owned-names (fn [s] (into (or s #{}) (keys owned-decls))))
         (step-kernel [:insert actor comp])))))

(defn- spec-dep-keywords [spec]
  (let [ds (:depends-on spec)]
    (when (and (coll? ds) (not (map? ds)))
      (filter keyword? ds))))

(defn attach [state plugin handle placement]
  (let [plugin (validate-plugin plugin)
        state (if (plugin-uses-resources? plugin) (ensure-resources-slot state) state)
        source-id (:cordis/source-id (meta plugin))
        override (:override placement)
        resolved (resolve-placement plugin placement)
        req-set (:reqs resolved)
        legacy? (legacy-target-plugin? plugin)
        target (when (contains? plugin :target) (get placement :override (:target plugin)))
        ;; Legacy :target attachments must find an active target immediately and check mutability.
        _ (when legacy?
            (if-let [[_ _ slot] (find-active-slot state target)]
              (when (:unmodifiable (:options slot))
                (fail "Entrypoint is unmodifiable" {:name target}))
              (if (reserved-entrypoint? state target)
                (fail "Entrypoint is not active" {:name target :reason :inactive})
                (fail "Unknown entrypoint" {:name target}))))
        declared-decls (plugin-declared-provisions plugin)
        _ (doseq [[k {:keys [base options]}] declared-decls]
            (accepted k options base))
        declared-keys (set (keys declared-decls))
        _ (check-parent-owned-cycle! req-set declared-keys)
        _ (check-duplicate-provisions! state declared-keys)
        [state order] (fresh-seq state)
        installed-decls
        (if-let [install (:install plugin)]
          (let [observed-keys (into #{} (mapcat :reqs)
                                    (all-fiber-nodes state #{} [[plugin placement order nil]]))
                installers [{:reqs req-set :old-owned #{}}]
                _ (probe-candidate! state state [] installers [[plugin placement order nil]]
                                    declared-keys #{}
                                    #(insert-candidate-fiber % handle order plugin placement [] resolved))
                reserved (into (reserved-names state) declared-keys)
                [decls _]
                (run-installer-staged
                  install reserved #{} req-set
                  (fn [staged-so-far _ name base opts]
                    (when (contains? observed-keys name)
                      (let [candidate-decls (conj staged-so-far {:name name :base base :options opts})
                            staged-names (map :name candidate-decls)
                            supplied (into declared-keys staged-names)]
                        (probe-candidate! state state [] installers [[plugin placement order staged-names]]
                                          supplied #{}
                                          #(insert-candidate-fiber % handle order plugin placement candidate-decls resolved))))))]
            decls)
          [])
        owned-decls (into declared-decls
                          (map (fn [{:keys [name base options]}] [name {:base base :options options}]))
                          installed-decls)
        _ (check-parent-owned-cycle! req-set (set (keys owned-decls)))
        base-info {:source-id source-id
                   :override override
                   :has-override? (contains? placement :override)}
        st' (insert-committed-fiber state handle order plugin placement installed-decls owned-decls base-info resolved)
        actor (get-in st' [:handles handle :actor])]
    (-> st'
        (assoc :quiesce-hints {:skip-teardown? true :inserted [actor] :skip-gc? true})
        quiesce)))

;; ---- Detach (with owned-subtree cascade check across active and inactive handles) ----

(defn- owned-entrypoints-of [{:keys [handles]} handle]
  (set (keys (get-in handles [handle :owned-decls]))))

(defn- build-cascade-indexes
  "Build per-operation reverse indexes over live handles once for cascade-handles-many:
  - `:target->handles` {ep -> [ordered handles]}
  - `:res->dep-handles` {res-id -> [ordered handles]} (only when `cascade?` is true),
    derived from active `:cordis/resources` layers for active handles (so dormant
    children neither retire healthy parents nor shadow parent dependencies), and
    from non-flattening declarations for completely dormant handles."
  [state cascade?]
  (let [{:keys [handles cut]} state
        ordered-entries (sort-by (comp :order val) handles)
        target->handles
        (reduce (fn [acc [h {:keys [target-keys]}]]
                  (reduce (fn [m t] (update m t (fnil conj []) h)) acc target-keys))
                {}
                ordered-entries)
        res->dep-handles
        (when cascade?
          (let [fibers (:fibers cut)
                active-by-handle
                (when-let [[_ _ slot] (find-active-slot state :cordis/resources)]
                  (reduce (fn [m {:keys [handle values]}]
                            (if (and handle (map? values))
                              (update m handle (fnil into #{})
                                      (mapcat (comp spec-dep-keywords val) values))
                              m))
                          {}
                          (vals (:layers slot))))]
            (reduce (fn [acc [h {:keys [actor plugin]}]]
                      (let [parent-active? (= :active (:phase (get fibers actor)))
                            deps (if parent-active?
                                   (get active-by-handle h #{})
                                   (into #{}
                                         (mapcat (comp spec-dep-keywords val))
                                         (concat (:resources plugin)
                                                 (mapcat :resources (:children plugin)))))]
                        (reduce (fn [m r] (update m r (fnil conj []) h)) acc deps)))
                    {}
                    ordered-entries)))]
    {:target->handles target->handles
     :res->dep-handles res->dep-handles}))

(defn- lost-active-resources
  "Simulate retiring `retired-handles` in pure `cordis.core` and return the set
  of currently active resource IDs that disappear from `:cordis/resources`."
  [state before-active retired-handles]
  (let [actors (vec (keep #(let [a (get-in state [:handles % :actor])]
                             (when (contains? (:fibers (:cut state)) a) a))
                          retired-handles))]
    (if (empty? actors)
      #{}
      (let [torn (quiesce-teardown (reduce (fn [st actor] (step-kernel st [:retire actor])) state actors))
            torn-with-provs (assoc torn :active-providers (active-providers (:cut torn)))
            after-active (set (keys (desired-resources torn-with-provs)))]
        (set/difference before-active after-active)))))

(defn- cascade-handles-many
  "Compute the handles to retire when detaching one or more root handles together.
  Roots are pre-seeded in `seen` so handles detached in the same batch never block
  or double-retire one another. Traverses all live handles targeting owned
  entrypoints, and when `:cascade?` is true expands via an inflationary fixpoint
  over handles depending on active resources lost in the tentatively quiesced cut."
  [state roots cascade?]
  (let [roots (vec (distinct roots))]
    (if (and (not cascade?)
             (every? #(empty? (get-in state [:handles % :owned-decls])) roots))
      roots
      (let [{:keys [target->handles res->dep-handles]} (build-cascade-indexes state cascade?)
            before-active (when cascade? (set (keys (desired-resources state))))]
        (loop [pending roots seen (set roots) result []]
          (if-let [handle (peek pending)]
            (let [owned (owned-entrypoints-of state handle)
                  info (get-in state [:handles handle])
                  installed-set (set (:installed-names info))
                  ep-children (into []
                                    (comp (mapcat #(get target->handles %))
                                          (distinct)
                                          (remove seen))
                                    owned)
                  blocking (filter (fn [ch]
                                     (let [{ch-plugin :plugin ch-targets :target-keys} (get-in state [:handles ch])]
                                       (or (some installed-set ch-targets)
                                           (legacy-target-plugin? ch-plugin))))
                                   ep-children)]
              (when (and (seq blocking) (not cascade?))
                (fail "Owned entrypoints have attachments" {:handle handle :owned owned}))
              (let [to-cascade (if cascade? ep-children [])]
                (recur (into (pop pending) to-cascade)
                       (into seen to-cascade)
                       (conj result handle))))
            (if (and cascade? (seq before-active))
              (let [lost-res (lost-active-resources state before-active result)
                    res-children (into []
                                       (comp (mapcat #(get res->dep-handles %))
                                             (distinct)
                                             (remove seen))
                                       lost-res)]
                (if (seq res-children)
                  (recur res-children (into seen res-children) result)
                  result))
              result)))))))

(defn- cascade-handles
  "Compute the handles to retire when detaching root.
  Traverses all live handles (both active and inactive) targeting any entrypoint
  owned by root or its descendants."
  [state root cascade?]
  (cascade-handles-many state [root] cascade?))

(defn detach-handles-with-report
  "Detach one or more handles together in a single quiescence pass, returning
  {:state next-state
   :retired-handles [...]      ;; all retired handles in cascade retirement order
   :affected-plugin-ids [...]  ;; distinct non-nil source-ids with >=1 retired handle
   :retired-plugin-ids [...]}  ;; distinct non-nil source-ids with zero remaining live handles"
  [state handles options]
  (check-fields options #{:cascade?})
  (let [cascade? (get options :cascade? false)
        _ (when-not (boolean? cascade?) (fail "Expected a boolean cascade option" {:options options}))
        roots (vec (distinct handles))]
    (doseq [h roots]
      (when-not (contains? (:handles state) h)
        (fail "Unknown attachment" {:handle h})))
    (if (empty? roots)
      {:state state
       :retired-handles []
       :affected-plugin-ids []
       :retired-plugin-ids []}
      (let [ordered-roots (vec (sort-by #(get-in state [:handles % :order]) roots))
            retired-handles (cascade-handles-many state ordered-roots cascade?)
            retired-actors (mapv #(get-in state [:handles % :actor]) retired-handles)
            removed-stages (into [] (mapcat #(get-in state [:handles % :owned-stages])) retired-handles)
            removed-owned (into [] (mapcat #(keys (get-in state [:handles % :owned-decls]))) retired-handles)
            affected-ids (vec (distinct (keep #(get-in state [:handles % :source-id]) retired-handles)))
            state' (reduce (fn [st actor] (step-kernel st [:retire actor])) state retired-actors)
            state' (quiesce (assoc state' :quiesce-hints
                                   {:retired retired-actors
                                    :removed-stages removed-stages}))
            next-state (-> state'
                           (update :handles #(reduce dissoc % retired-handles))
                           (update :actor->handle #(reduce dissoc % retired-actors))
                           (update :owned-names (fn [s] (reduce disj (or s #{}) removed-owned))))
            remaining-ids (into #{} (keep (comp :source-id val)) (:handles next-state))
            retired-ids (filterv #(not (contains? remaining-ids %)) affected-ids)]
        {:state next-state
         :retired-handles retired-handles
         :affected-plugin-ids affected-ids
         :retired-plugin-ids retired-ids}))))

(defn detach-handles
  "Detach one or more handles together in a single quiescence pass.
  Handles in the batch do not block one another when :cascade? is false and are
  never double-retired when :cascade? is true."
  [state handles options]
  (:state (detach-handles-with-report state handles options)))

(defn detach-with-report
  "Detach a single handle and return the detach report map {:state :retired-handles
  :affected-plugin-ids :retired-plugin-ids}."
  [state handle options]
  (detach-handles-with-report state [handle] options))

(defn detach [state handle options]
  (detach-handles state [handle] options))

;; ---- Atomic hot-reload across all live handles of a file plugin ID ----

(defn- reload-handles [{:keys [handles]} id new-plugin]
  (let [live (filter (fn [[_ info]] (= id (:source-id info))) handles)]
    (doseq [[_ {:keys [plugin has-override? override]}] live]
      (if has-override?
        (do
          (when-not (contains? new-plugin :target)
            (fail "Cannot reload a pinned attachment without a :target transform"
                  {:override override}))
          (effective-extends new-plugin {:override override})
          (doseq [child (:children new-plugin)]
            (effective-child-extends new-plugin child {:override override})))
        (when (and (contains? plugin :target)
                   (not= (:target new-plugin) (:target plugin)))
          (fail "Cannot change the target of a live attachment"
                {:target (:target new-plugin) :previous-target (:target plugin)}))))
    (mapv key (sort-by (comp :order val) live))))

(defn- old-entrypoint-specs
  "Read declared base/options and external live attachment presence for names
  owned by handles being replaced/removed, using a single O(H) scan."
  [state replaced-handles]
  (let [replaced-set (set replaced-handles)
        ext-targets
        (reduce (fn [acc [h {:keys [target-keys]}]]
                  (if (contains? replaced-set h)
                    acc
                    (into acc target-keys)))
                #{}
                (:handles state))]
    (into {}
          (for [h replaced-handles
                [name {:keys [base options]}] (get-in state [:handles h :owned-decls])]
            [name {:base base
                   :options options
                   :has-external-attachments? (contains? ext-targets name)}]))))

(defn- validate-unmodifiable-renewal!
  "Enforce :unmodifiable and :ownership :disjoint retention/locking rules on a
  renewed entrypoint. An already-protected declaration may be retained with the
  identical base and options even when dormant consumers target it; locking a
  previously modifiable entrypoint fails if any external or replacement
  attachment targets it; flipping :ownership (:disjoint <-> :shared) fails when
  any external or replacement attachment targets it."
  [old-specs replacement-targets name base opts]
  (when-let [{old-base :base old-options :options
              ext? :has-external-attachments?} (get old-specs name)]
    (when (and (not= (:ownership old-options) (:ownership opts))
               (or ext? (contains? replacement-targets name)))
      (fail "Cannot change :ownership of an entrypoint with attachments" {:name name}))
    (if (:unmodifiable old-options)
      (when-not (and (= base old-base) (= opts old-options))
        (fail "Cannot edit an unmodifiable entrypoint" {:name name}))
      (when (and (:unmodifiable opts)
                 (or ext? (contains? replacement-targets name)))
        (fail "Entrypoint with attachments cannot be unmodifiable" {:name name})))))

(defn- teardown-for-reload [state old-handles surplus-handles]
  (let [old-actors (mapv #(get-in state [:handles % :actor]) old-handles)
        surplus-owned (into [] (mapcat #(keys (get-in state [:handles % :owned-decls]))) surplus-handles)]
    (-> (reduce (fn [st actor] (step-kernel st [:retire actor])) state old-actors)
        (assoc :quiesce-hints {:retired old-actors})
        quiesce-teardown
        (dissoc :quiesce-hints :quiesce-td-dirty :quiesce-td-removed?)
        (update :actor->handle #(reduce dissoc % old-actors))
        (update :handles #(reduce dissoc % surplus-handles))
        (update :owned-names (fn [s] (reduce disj (or s #{}) surplus-owned))))))

(defn- insert-reload-fibers
  "Insert compiled replacement fibers for target-specs into a torn-down state.
  install-decls-by-handle maps handle -> staged install declarations."
  [torn-down target-specs new-plugin resolved-by-handle install-decls-by-handle]
  (reduce
    (fn [st {:keys [handle order placement]}]
      (let [install-decls (get install-decls-by-handle handle [])]
        (insert-candidate-fiber st handle order new-plugin placement install-decls
                                (get resolved-by-handle handle))))
    torn-down
    target-specs))

(defn- check-omitted-attachments! [old-specs replacement-targets omitted]
  (doseq [name omitted]
    (when (or (get-in old-specs [name :has-external-attachments?])
              (contains? replacement-targets name))
      (fail "Reload would remove an entrypoint with attachments" {:name name}))))

(defn- build-reload-cand-specs [target-specs plugin installs-map]
  (mapv (fn [{:keys [handle order placement]}]
          [plugin placement order (map :name (get installs-map handle))])
        target-specs))

(defn- remaining-installer-specs [req-sets old-owned-by-handle handles]
  (mapv (fn [h] {:reqs (get req-sets h) :old-owned (get old-owned-by-handle h #{})})
        handles))

(defn- validate-reload-provisions!
  [target-handles old-owned-by-handle old-specs replacement-targets req-sets base-reserved declared-decls declared-keys]
  (reduce (fn [claimed handle]
            (let [own-old (get old-owned-by-handle handle #{})
                  reserved (into base-reserved claimed)]
              (check-parent-owned-cycle! (get req-sets handle) declared-keys)
              (doseq [k (sort declared-keys)]
                (let [{:keys [base options]} (get declared-decls k)
                      renewing? (contains? own-old k)]
                  (when (and (not renewing?) (contains? reserved k))
                    (fail "Duplicate entrypoint" {:name k}))
                  (accepted k options base)
                  (validate-unmodifiable-renewal! old-specs replacement-targets k base options)))
              (into claimed declared-keys)))
          #{} target-handles))

(defn- collect-deferred-legacy-targets
  [state torn-down target-specs teardown-handles plugin old-owned-by-handle declared-keys]
  (when (legacy-target-plugin? plugin)
    (let [surviving-active (active-providers (:cut torn-down))
          surviving-reserved (reserved-names (-> torn-down
                                                 (dissoc :owned-names)
                                                 (update :handles #(reduce dissoc % teardown-handles))))
          has-install? (some? (:install plugin))
          multi-handle? (> (count target-specs) 1)]
      (reduce
        (fn [acc {:keys [handle placement existing?]}]
          (let [info (when existing? (get-in state [:handles handle]))
                old-plugin (:plugin info)
                old-target (when (and existing? (contains? old-plugin :target))
                             (if (:has-override? info) (:override info) (:target old-plugin)))
                t (get placement :override (:target plugin))
                was-same-legacy? (boolean (and existing? (legacy-target-plugin? old-plugin) (= old-target t)))]
            (if (contains? surviving-active t)
              (do
                (when-not existing?
                  (when-let [[_ _ slot] (find-active-slot torn-down t)]
                    (when (:unmodifiable (:options slot))
                      (fail "Entrypoint is unmodifiable" {:name t}))))
                acc)
              (cond
                (some (fn [[h2 owned]] (and (not= h2 handle) (contains? owned t))) old-owned-by-handle)
                (conj acc {:handle handle :target t
                           :was-same-legacy? was-same-legacy?
                           :requires-renewal? true})

                (and multi-handle? (or (contains? declared-keys t) has-install?))
                (conj acc {:handle handle :target t
                           :was-same-legacy? was-same-legacy?
                           :requires-renewal? (not (contains? surviving-reserved t))})

                (not (contains? surviving-reserved t))
                (fail "Unknown entrypoint" {:name t})

                was-same-legacy?
                (conj acc {:handle handle :target t
                           :was-same-legacy? was-same-legacy?
                           :requires-renewal? false})

                :else
                (fail "Entrypoint is not active" {:name t :reason :inactive})))))
        [] target-specs))))

(defn- plan-reload-with-installers
  [state torn-down target-specs teardown-handles plugin resolved-by-handle req-sets old-owned-by-handle old-specs
   replacement-targets base-reserved declared-decls declared-keys]
  (let [install (:install plugin)
        target-handles (mapv :handle target-specs)
        probe-installs!
        (fn [installers installs-map omitted-set]
          (let [supplied (into declared-keys (mapcat #(map :name %)) (vals installs-map))
                cand-specs (build-reload-cand-specs target-specs plugin installs-map)]
            (probe-candidate! torn-down state teardown-handles installers cand-specs supplied omitted-set
                              #(insert-reload-fibers % target-specs plugin resolved-by-handle installs-map))))
        observed-keys (into #{} (mapcat :reqs)
                            (all-fiber-nodes state (set teardown-handles)
                                             (build-reload-cand-specs target-specs plugin {})))
        _ (probe-installs! (remaining-installer-specs req-sets old-owned-by-handle target-handles) {} #{})
        [plans _ _]
        (reduce
          (fn [[acc claimed-new completed-omitted] [idx {:keys [handle order placement base-info]}]]
            (let [req-set (get req-sets handle)
                  own-old (get old-owned-by-handle handle #{})
                  reserved-after-prov (into (into base-reserved claimed-new) declared-keys)
                  remaining-pending (reduce disj own-old declared-keys)
                  prior-installs (into {} (map (juxt :handle :install-decls)) acc)
                  remaining-installers (remaining-installer-specs req-sets old-owned-by-handle
                                                                  (subvec target-handles idx))
                  [install-decls omitted]
                  (run-installer-staged
                    install reserved-after-prov remaining-pending req-set
                    (fn [staged-so-far _renewing? name base opts]
                      (validate-unmodifiable-renewal! old-specs replacement-targets name base opts)
                      (when (contains? observed-keys name)
                        (probe-installs! remaining-installers
                                         (assoc prior-installs handle (conj staged-so-far {:name name :base base :options opts}))
                                         completed-omitted))))
                  owned-decls (into declared-decls
                                    (map (fn [{:keys [name base options]}]
                                           [name {:base base :options options}]))
                                    install-decls)
                  _ (check-parent-owned-cycle! req-set (set (keys owned-decls)))
                  _ (check-omitted-attachments! old-specs replacement-targets omitted)
                  next-omitted (into completed-omitted omitted)]
              (when (< (inc idx) (count target-handles))
                (probe-installs! (remaining-installer-specs req-sets old-owned-by-handle (subvec target-handles (inc idx)))
                                 (assoc prior-installs handle install-decls)
                                 next-omitted))
              [(conj acc {:handle handle :order order :info base-info :placement placement
                          :install-decls install-decls :omitted omitted
                          :owned-decls owned-decls})
               (into claimed-new (keys owned-decls))
               next-omitted]))
          [[] #{} #{}]
          (map-indexed vector target-specs))]
    plans))

(defn- verify-deferred-legacy-targets! [prev-state next-state deferred-legacy-targets]
  (doseq [{:keys [target was-same-legacy?]} deferred-legacy-targets]
    (when-not (contains? (:active-providers next-state) target)
      (when-not (and was-same-legacy?
                     (not (contains? (:active-providers prev-state) target)))
        (fail "Entrypoint is not active" {:name target :reason :inactive})))))

(defn- reconcile-plugin-handles
  "Unified atomic reload/restore pass over `target-specs` (kept and/or newly
  allocated placements) while tearing down `teardown-handles` (`kept + surplus`)
  and removing `surplus-handles` in one quiescence pass."
  [state plugin target-specs teardown-handles surplus-handles]
  (let [state (if (plugin-uses-resources? plugin) (ensure-resources-slot state) state)
        prev-state state
        target-handles (mapv :handle target-specs)
        old-owned-by-handle (into {} (map (fn [h] [h (owned-entrypoints-of state h)])) teardown-handles)
        old-specs (old-entrypoint-specs state teardown-handles)
        resolved-by-handle (into {} (map (fn [{:keys [handle placement]}]
                                           [handle (resolve-placement plugin placement)]))
                                 target-specs)
        req-sets (into {} (map (fn [[h res]] [h (:reqs res)])) resolved-by-handle)
        replacement-targets (into #{} (mapcat :target-keys) (vals resolved-by-handle))
        torn-down (teardown-for-reload state teardown-handles surplus-handles)
        base-reserved (reserved-names torn-down)
        declared-decls (plugin-declared-provisions plugin)
        declared-keys (set (keys declared-decls))
        _ (validate-reload-provisions! target-handles old-owned-by-handle old-specs
                                       replacement-targets req-sets base-reserved
                                       declared-decls declared-keys)
        deferred-legacy-targets (collect-deferred-legacy-targets
                                  state torn-down target-specs teardown-handles plugin old-owned-by-handle declared-keys)
        plans (if (:install plugin)
                (plan-reload-with-installers
                  state torn-down target-specs teardown-handles plugin resolved-by-handle req-sets
                  old-owned-by-handle old-specs replacement-targets base-reserved declared-decls declared-keys)
                (mapv (fn [{:keys [handle order placement base-info]}]
                        (let [own-old (get old-owned-by-handle handle #{})]
                          {:handle handle :order order :info base-info :placement placement
                           :install-decls [] :omitted (reduce disj own-old declared-keys)
                           :owned-decls declared-decls}))
                      target-specs))
        _ (when-not (:install plugin)
            (doseq [{:keys [omitted]} plans]
              (check-omitted-attachments! old-specs replacement-targets omitted)))
        _ (when (seq surplus-handles)
            (let [all-new-owned (into #{} (mapcat (comp keys :owned-decls)) plans)
                  surplus-omitted (into #{}
                                        (comp (mapcat #(get old-owned-by-handle % #{}))
                                              (remove all-new-owned))
                                        surplus-handles)]
              (check-omitted-attachments! old-specs replacement-targets surplus-omitted)))
        _ (doseq [{h :handle t :target :keys [requires-renewal?]} deferred-legacy-targets
                  :when requires-renewal?]
            (when-not (some (fn [{h2 :handle owned :owned-decls}]
                              (and (not= h2 h) (contains? owned t)))
                            plans)
              (fail "Unknown entrypoint" {:name t})))
        torn-down-clean (update torn-down :owned-names
                                (fn [s] (reduce disj (or s #{}) (mapcat val old-owned-by-handle))))
        state (reduce
                (fn [st {:keys [handle order info placement install-decls owned-decls]}]
                  (insert-committed-fiber st handle order plugin placement install-decls
                                          owned-decls info (get resolved-by-handle handle)))
                torn-down-clean
                plans)
        state (quiesce state)]
    (verify-deferred-legacy-targets! prev-state state deferred-legacy-targets)
    state))

(defn reload-attachments [state id plugin]
  (let [plugin (validate-plugin plugin)
        live-handles (reload-handles state id plugin)]
    (if (empty? live-handles)
      state
      (let [target-specs (mapv (fn [h]
                                 (let [info (get-in state [:handles h])]
                                   {:handle h
                                    :order (:order info)
                                    :placement (handle-placement info)
                                    :base-info info
                                    :existing? true}))
                               live-handles)]
        (reconcile-plugin-handles state plugin target-specs live-handles [])))))

(defn restore-attachments
  "Atomically restore all attachments of `id` to `plugin` with the exact ordered
  `placements` vector in one combined validation, installer, and quiescence pass.
  Supports mutual/dependent placements (e.g. a missing placement providing an
  entrypoint targeted by a kept placement) with at-most-once installer execution."
  [state id plugin placements]
  (let [plugin (validate-plugin plugin)
        cur-handles (->> (:handles state)
                         (filter (fn [[_ info]] (= id (:source-id info))))
                         (sort-by (comp :order val))
                         (mapv key))]
    (if (empty? placements)
      (if (seq cur-handles)
        (detach-handles state cur-handles {})
        state)
      (let [[state target-specs used-handles]
            (reduce
              (fn [[st specs used] pl]
                (let [match-h (first
                                (filter (fn [h]
                                          (and (not (contains? used h))
                                               (let [info (get-in st [:handles h])
                                                     old-p (:plugin info)]
                                                 (and (= (handle-placement info) pl)
                                                      (if (:has-override? info)
                                                        (contains? plugin :target)
                                                        (or (not (contains? old-p :target))
                                                            (= (:target plugin) (:target old-p))))))))
                                        cur-handles))]
                  (if match-h
                    (let [info (get-in st [:handles match-h])]
                      [st
                       (conj specs {:handle match-h
                                    :order (:order info)
                                    :placement pl
                                    :base-info info
                                    :existing? true})
                       (conj used match-h)])
                    (let [[st' order] (fresh-seq st)
                          h (Object.)
                          base-info {:source-id id
                                     :override (:override pl)
                                     :has-override? (contains? pl :override)}]
                      [st'
                       (conj specs {:handle h
                                    :order order
                                    :placement pl
                                    :base-info base-info
                                    :existing? false})
                       used]))))
              [state [] #{}]
              placements)
            surplus-handles (filterv #(not (contains? used-handles %)) cur-handles)]
        (reconcile-plugin-handles state plugin target-specs cur-handles surplus-handles)))))
