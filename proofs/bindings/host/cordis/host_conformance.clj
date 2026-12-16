(ns cordis.host-conformance
  "Differential conformance driver comparing live Clojure `cordis.registry`
  functions directly against the verified Lean `cordis-host-check` executable."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [cordis :as cordis]
            [cordis.core :as core]
            [cordis.registry :as reg]
            [cordis.resources :as res])
  (:import [java.io BufferedReader BufferedWriter InputStreamReader OutputStreamWriter]
           [java.util Random]))

;; ---- Minimal self-contained JSON serializer/parser (keeps host classpath clean) ----

(defn- escape-json [^String s]
  (let [sb (StringBuilder.)
        n (.length s)]
    (dotimes [i n]
      (let [ch (.charAt s i)
            code (int ch)]
        (case ch
          \\ (.append sb "\\\\")
          \" (.append sb "\\\"")
          \backspace (.append sb "\\b")
          \formfeed (.append sb "\\f")
          \newline (.append sb "\\n")
          \return (.append sb "\\r")
          \tab (.append sb "\\t")
          (if (< code 0x20)
            (.append sb (format "\\u%04x" code))
            (.append sb ch)))))
    (str sb)))

(defn- to-json [x]
  (cond
    (nil? x) "null"
    (boolean? x) (if x "true" "false")
    (integer? x) (str x)
    (string? x) (str "\"" (escape-json x) "\"")
    (keyword? x) (str "\"" (escape-json (if (namespace x) (str (namespace x) "/" (name x)) (name x))) "\"")
    (map? x) (str "{" (str/join "," (for [[k v] x] (str (to-json (if (keyword? k) (name k) (str k))) ":" (to-json v)))) "}")
    (sequential? x) (str "[" (str/join "," (map to-json x)) "]")
    (set? x) (to-json (vec x))
    :else (throw (ex-info "Unsupported JSON value" {:value x}))))

(defn- parse-json [^String s]
  (let [n (.length s)
        pos (volatile! 0)
        skip-ws (fn []
                  (while (and (< @pos n) (Character/isWhitespace (.charAt s @pos)))
                    (vswap! pos inc)))
        read-str (fn []
                   (vswap! pos inc) ;; skip '"'
                   (let [sb (StringBuilder.)]
                     (loop []
                       (let [ch (.charAt s @pos)]
                         (vswap! pos inc)
                         (cond
                           (= ch \") (str sb)
                           (= ch \\) (let [esc (.charAt s @pos)]
                                       (vswap! pos inc)
                                       (case esc
                                         \" (.append sb \")
                                         \\ (.append sb \\)
                                         \/ (.append sb \/)
                                         \b (.append sb \backspace)
                                         \f (.append sb \formfeed)
                                         \n (.append sb \newline)
                                         \r (.append sb \return)
                                         \t (.append sb \tab)
                                         \u (let [hex (.substring s @pos (+ @pos 4))]
                                              (vswap! pos + 4)
                                              (.append sb (char (Integer/parseInt hex 16))))
                                         (.append sb esc))
                                       (recur))
                           :else (do (.append sb ch) (recur)))))))
        read-num (fn []
                   (let [start @pos]
                     (when (and (< @pos n) (= (.charAt s @pos) \-)) (vswap! pos inc))
                     (while (and (< @pos n) (Character/isDigit (.charAt s @pos)))
                       (vswap! pos inc))
                     (Long/parseLong (.substring s start @pos))))]
    (letfn [(read-val []
              (skip-ws)
              (let [ch (.charAt s @pos)]
                (case ch
                  \" (read-str)
                  \[ (do
                       (vswap! pos inc)
                       (skip-ws)
                       (if (= (.charAt s @pos) \])
                         (do (vswap! pos inc) [])
                         (loop [acc []]
                           (let [v (read-val)]
                             (skip-ws)
                             (let [c (.charAt s @pos)]
                               (vswap! pos inc)
                               (if (= c \]) (conj acc v) (recur (conj acc v))))))))
                  \{ (do
                       (vswap! pos inc)
                       (skip-ws)
                       (if (= (.charAt s @pos) \})
                         (do (vswap! pos inc) {})
                         (loop [acc {}]
                           (skip-ws)
                           (let [k (keyword (read-str))]
                             (skip-ws)
                             (vswap! pos inc) ;; ':'
                             (let [v (read-val)]
                               (skip-ws)
                               (let [c (.charAt s @pos)]
                                 (vswap! pos inc)
                                 (if (= c \}) (assoc acc k v) (recur (assoc acc k v)))))))))
                  \t (do (vswap! pos + 4) true)
                  \f (do (vswap! pos + 5) false)
                  \n (do (vswap! pos + 4) nil)
                  (read-num))))]
      (read-val))))

;; ---- Subprocess client for Lean cordis-host-check ----

(defn- with-lean-oracle [exe-path f]
  (let [proc (.start (ProcessBuilder. ^java.util.List [exe-path]))
        in (BufferedWriter. (OutputStreamWriter. (.getOutputStream proc) "UTF-8"))
        out (BufferedReader. (InputStreamReader. (.getInputStream proc) "UTF-8"))
        ask (fn [req]
              (.write in (to-json req))
              (.newLine in)
              (.flush in)
              (let [line (.readLine out)]
                (when-not line
                  (throw (ex-info "Lean oracle closed unexpectedly" {:req req})))
                (let [resp (parse-json line)]
                  (when (:parseError resp)
                    (throw (ex-info "Lean oracle parse error" {:req req :resp resp})))
                  resp)))]
    (try
      (f ask)
      (finally
        (.close in)
        (.waitFor proc)))))

(defn- encode-jvm-str
  "Injective printable-ASCII encoding of a JVM String by 16-bit UTF-16 code units,
  preserving unpaired surrogates (e.g. U+D800 vs '?') and control chars across UTF-8 pipes."
  [^String s]
  (let [sb (StringBuilder.)
        n (.length s)]
    (dotimes [i n]
      (let [ch (.charAt s i)
            code (int ch)]
        (if (and (>= code 0x20) (< code 0x7f) (not= ch \\))
          (.append sb ch)
          (.append sb (format "\\u%04x" code)))))
    (str sb)))

(defn- kw->str
  "Injective encoding of Clojure keywords preserving nil-namespace vs namespaced
  distinction and exact UTF-16 code units."
  [k]
  (if (keyword? k)
    (if-let [ns (namespace k)]
      (let [ens (encode-jvm-str ns)
            enm (encode-jvm-str (name k))]
        (str "ns:" (count ens) ":" ens ":" enm))
      (str "kw:" (encode-jvm-str (name k))))
    (str "raw:" (encode-jvm-str (str k)))))

;; ---- Private Clojure registry var handles ----

(def ^:private reachable-labels* @(var reg/reachable-labels))
(def ^:private apply-layer* @(var reg/apply-layer))
(def ^:private make-slot* @(var reg/make-slot))
(def ^:private add-layer* @(var reg/add-layer-to-slot))
(def ^:private remove-layer* @(var reg/remove-layer-from-slot))
(def ^:private recompute-slot-result* @(var reg/recompute-slot-result))
(def ^:private layer-op* @(var reg/layer-op))
(def ^:private slot-result* @(var reg/slot-result))
(def ^:private options-for* @(var reg/options-for))
(def ^:private deferred-min-ranks* @(var reg/deferred-min-ranks))
(def ^:private check-slot-errors!* @(var reg/check-slot-errors!))
(def ^:private validate-plugin* @(var reg/validate-plugin))
(def ^:private effective-extends* @(var reg/effective-extends))
(def ^:private effective-requires* @(var reg/effective-requires))
(def ^:private plugin-declared-provisions* @(var reg/plugin-declared-provisions))
(def ^:private check-parent-owned-cycle!* @(var reg/check-parent-owned-cycle!))
(def ^:private validate-eff-children* @(var reg/validate-effective-children!))
(def ^:private compile-plugin-fiber* @(var reg/compile-plugin-fiber))
(def ^:private cascade-handles* @(var reg/cascade-handles))
(def ^:private extension-layer* @(var reg/extension-layer))
(def ^:private active-providers* @(var reg/active-providers))
(def ^:private quiesce-teardown* @(var reg/quiesce-teardown))
(def ^:private quiesce-activate* @(var reg/quiesce-activate))
(def ^:private step-kernel* @(var reg/step-kernel))
(def ^:private resolve-view* @(var reg/resolve-view))

(defn- check-eq! [label expected actual ctx]
  (when-not (= expected actual)
    (throw (ex-info (str "Conformance mismatch in " label)
                    {:expected expected :actual actual :context ctx}))))

;; ---- 1. Program.reachableLabels vs cordis.registry/reachable-labels ----

(defn- test-reachable! [ask ^Random rng]
  (let [checked (atom 0)]
    ;; Targeted JSON round-trip with control chars (tab + newline) & lone UTF-16 surrogate
    (let [k1 (keyword "app" "s\t1")
          k2 (keyword "app" "s\n2")
          k3 (keyword "app" (str "p" (char 0xD800)))
          k4 :app/p?
          program {k1 {:action [:unit] :next k2}
                   k2 {:action [:unit] :next k3}
                   k3 {:action [:unit]}
                   k4 {:action [:unit]}}
          fibers {:a0 {:component (core/component #{} #{} k1) :pc nil}}
          clj-res (set (map kw->str (reachable-labels* {:cut {:fibers fibers} :program program})))
          lean-res (set (:labels (ask {:reachable
                                       {:prog [{:label (kw->str k1) :next (kw->str k2) :childEntry nil}
                                               {:label (kw->str k2) :next (kw->str k3) :childEntry nil}
                                               {:label (kw->str k3) :next nil :childEntry nil}
                                               {:label (kw->str k4) :next nil :childEntry nil}]
                                        :seeds [(kw->str k1)]}})))]
      (check-eq! "reachableLabels:control-and-surrogate" lean-res clj-res {:k1 k1 :k2 k2 :k3 k3})
      (swap! checked inc))
    (dotimes [trial 30]
      (let [n (+ 2 (.nextInt rng 10))
            labels (mapv #(keyword (if (zero? (mod % 3)) "ns" nil) (str "s" %)) (range n))
            pick-opt #(when (pos? (.nextInt rng 3)) (nth labels (.nextInt rng n)))
            specs (mapv (fn [lbl]
                          {:label lbl :next (pick-opt) :child (pick-opt)})
                        labels)
            program (into {}
                          (map (fn [{:keys [label next child]}]
                                 [label (cond-> {:action (if child
                                                           [:instantiate (core/component #{} #{} child)]
                                                           [:unit])}
                                          next (assoc :next next))]))
                          specs)
            n-seeds (inc (.nextInt rng (min 4 n)))
            seeds (vec (distinct (repeatedly n-seeds #(nth labels (.nextInt rng n)))))
            fibers (into {}
                         (map-indexed
                           (fn [i s]
                             [(keyword (str "a" i))
                              {:component (core/component #{} #{} s)
                               :pc (when (even? i) (nth labels (.nextInt rng n)))}]))
                         seeds)
            all-seeds (into [] (mapcat (fn [[_ {:keys [component pc]}]] (cond-> [(:entry component)] pc (conj pc)))) fibers)
            clj-res (set (map kw->str (reachable-labels* {:cut {:fibers fibers} :program program})))
            lean-req {:reachable
                      {:prog (mapv (fn [{:keys [label next child]}]
                                     {:label (kw->str label)
                                      :next (when next (kw->str next))
                                      :childEntry (when child (kw->str child))})
                                   specs)
                       :seeds (mapv kw->str all-seeds)}}
            lean-res (set (:labels (ask lean-req)))]
        (check-eq! "reachableLabels" lean-res clj-res {:trial trial})
        (swap! checked inc)))
    @checked))

;; ---- 2. Slot.makeSlot / layerOp / addLayer / removeLayer / forceSlot / slotResult ----

(def ^:private clj-preds
  {"any" (constantly true)
   "pos" pos?
   "nonneg" (complement neg?)})

(def ^:private clj-txs
  {"id" identity
   "inc" inc
   "dec" dec
   "mul2" #(* 2 %)
   "zero" (constantly 0)
   "fail" (fn [_] (throw (ex-info "boom" {})))})

(defn- classify-clj-err [e]
  (let [m (or (ex-message e) "")]
    (cond
      (str/includes? m "unmodifiable") "unmodifiable"
      (str/includes? m "Constraint replacement") "constraintRewriteDisabled"
      (str/includes? m "predicate") "rejected"
      :else "failed")))

(defn- op->clj-layer [op]
  (cond-> {:id (:id op) :handle :h :order (:order op)
           :child-index (:childIndex op) :kind :transform
           :transform (clj-txs (:tx op))}
    (:hasRewrite op)
    (assoc :has-rewrite? true
           :replace-accepts? (when-let [p (:rewritePred op)] (clj-preds p)))))

(defn- slot-eager? [slot]
  (let [c (:computed slot)]
    (boolean (or (not (delay? c)) (realized? c)))))

(defn- run-slot-case! [ask base pred-name unmod? allow-rw? ops]
  (let [opts (options-for* {:accepts? (clj-preds pred-name)
                            :unmodifiable unmod?
                            :allow-constraint-rewrite allow-rw?})
        apply-calls (atom 0)
        clj-out
        (with-redefs [reg/apply-layer (fn [n st l]
                                        (swap! apply-calls inc)
                                        (apply-layer* n st l))]
          (try
            (let [init (make-slot* :k base opts)
                  outcome
                  (reduce (fn [{:keys [slot trace eager-applies]} op]
                            (case (:kind op)
                              "remove"
                              (let [s' (remove-layer* :k slot (:id op))]
                                {:slot s' :trace (conj trace (slot-eager? s')) :eager-applies eager-applies})
                              "force"
                              (do
                                (slot-result* slot)
                                {:slot slot :trace (conj trace (slot-eager? slot)) :eager-applies eager-applies})
                              (let [layer (op->clj-layer op)
                                    op-fn (layer-op* :k layer)
                                    before @apply-calls
                                    res (op-fn slot)
                                    delta (- @apply-calls before)]
                                (if res
                                  (let [s' (first res)]
                                    {:slot s'
                                     :trace (conj trace (slot-eager? s'))
                                     :eager-applies (+ eager-applies delta)})
                                  (reduced {:declined true :maxRank (:max-rank slot)
                                            :trace trace :eager-applies (+ eager-applies delta)})))))
                          {:slot init :trace [] :eager-applies 0} ops)]
              (if (:declined outcome)
                {:ok false :error "unmodifiable" :errorRank nil :maxRank (:maxRank outcome)
                 :eagerTrace (:trace outcome) :eagerApplies (:eager-applies outcome)}
                (let [{:keys [slot trace eager-applies]} outcome
                      clj-res (slot-result* slot)]
                  (if-let [err (:error clj-res)]
                    {:ok false :error (classify-clj-err err) :errorRank (:error-rank clj-res)
                     :maxRank (:max-rank slot) :eagerTrace trace :eagerApplies eager-applies}
                    {:ok true :value (:value clj-res) :maxRank (:max-rank slot)
                     :eagerTrace trace :eagerApplies eager-applies}))))
            (catch clojure.lang.ExceptionInfo e
              {:ok false :error (classify-clj-err e) :errorRank nil :maxRank nil})))
        lean-out (ask {:slot {:base base :pred pred-name :unmodifiable unmod?
                              :allowRewrite allow-rw? :ops ops}})]
    (check-eq! "Slot" lean-out clj-out {:base base :pred pred-name :unmod unmod? :allowRw allow-rw? :ops ops})))

(defn- test-slots! [ask ^Random rng]
  (let [checked (atom 0)]
    ;; 1. Targeted Codex counterexample (inc then failing zero on pos predicate)
    (run-slot-case! ask 1 "pos" false false
                    [{:kind "add" :id "l1" :order 1 :childIndex -1 :tx "inc" :hasRewrite false :rewritePred nil}
                     {:kind "add" :id "l2" :order 2 :childIndex -1 :tx "zero" :hasRewrite false :rewritePred nil}])
    (swap! checked inc)
    ;; 2. Targeted invalid base rejected by make-slot (with empty and non-empty ops)
    (run-slot-case! ask 0 "pos" false false [])
    (run-slot-case! ask -1 "nonneg" false false
                    [{:kind "add" :id "l1" :order 1 :childIndex -1 :tx "inc" :hasRewrite false :rewritePred nil}])
    (swap! checked + 2)
    ;; 3. Targeted :unmodifiable true (empty succeeds; add & force-then-add decline via layer-op with observed trace)
    (run-slot-case! ask 1 "pos" true false [])
    (run-slot-case! ask 1 "pos" true false
                    [{:kind "add" :id "l1" :order 1 :childIndex -1 :tx "inc" :hasRewrite false :rewritePred nil}])
    (run-slot-case! ask 1 "pos" true false
                    [{:kind "force" :id "" :order 0 :childIndex -1 :tx "id" :hasRewrite false :rewritePred nil}
                     {:kind "add" :id "l1" :order 1 :childIndex -1 :tx "inc" :hasRewrite false :rewritePred nil}])
    (swap! checked + 3)
    ;; 4. Targeted forceSlot after non-tail insert, followed by tail append
    (run-slot-case! ask 1 "pos" false false
                    [{:kind "add" :id "l2" :order 2 :childIndex -1 :tx "mul2" :hasRewrite false :rewritePred nil}
                     {:kind "add" :id "l1" :order 1 :childIndex -1 :tx "inc" :hasRewrite false :rewritePred nil}
                     {:kind "force" :id "" :order 0 :childIndex -1 :tx "id" :hasRewrite false :rewritePred nil}
                     {:kind "add" :id "l3" :order 3 :childIndex -1 :tx "inc" :hasRewrite false :rewritePred nil}])
    (swap! checked inc)
    ;; 5. 60 randomized sequences mixing tail/non-tail adds, removes, forces, rewrites, unmodifiable, invalid base
    (let [pred-names ["any" "pos" "nonneg"]
          tx-names ["id" "inc" "dec" "mul2" "zero" "fail"]]
      (dotimes [_ 60]
        (let [pred-name (nth pred-names (.nextInt rng 3))
              invalid-base? (zero? (.nextInt rng 10))
              base (if invalid-base?
                     -1
                     (case pred-name "pos" (inc (.nextInt rng 5)) (.nextInt rng 5)))
              unmod? (zero? (.nextInt rng 7))
              allow-rw? (.nextBoolean rng)
              n-ops (+ 2 (.nextInt rng 10))
              ops (loop [i 0 live [] used-ranks #{} acc []]
                    (if (= i n-ops)
                      acc
                      (let [roll (.nextInt rng 10)]
                        (cond
                          (and (seq live) (< roll 3))
                          (let [lid (nth live (.nextInt rng (count live)))]
                            (recur (inc i) (vec (remove #{lid} live)) used-ranks
                                   (conj acc {:kind "remove" :id lid :order 0 :childIndex -1 :tx "id"
                                              :hasRewrite false :rewritePred nil})))
                          (= roll 3)
                          (recur (inc i) live used-ranks
                                 (conj acc {:kind "force" :id "" :order 0 :childIndex -1 :tx "id"
                                            :hasRewrite false :rewritePred nil}))
                          :else
                          (let [ord (inc (.nextInt rng 25))
                                cidx (- (.nextInt rng 4) 1)
                                rk [ord cidx]]
                            (if (contains? used-ranks rk)
                              (recur (inc i) live used-ranks acc)
                              (let [lid (str "L" i)
                                    rw? (zero? (.nextInt rng 4))
                                    rw-pred (when (and rw? (.nextBoolean rng)) (nth pred-names (.nextInt rng 3)))]
                                (recur (inc i) (conj live lid) (conj used-ranks rk)
                                       (conj acc {:kind "add" :id lid :order ord :childIndex cidx
                                                  :tx (nth tx-names (.nextInt rng (count tx-names)))
                                                  :hasRewrite rw? :rewritePred rw-pred})))))))))]
          (run-slot-case! ask base pred-name unmod? allow-rw? ops)
          (swap! checked inc))))
    @checked))

;; ---- 3. Probe.deferredRankEntries & Probe.checkSlotErrors vs cordis.registry ----

(defn- plugin->lean-nodes
  "Independent spec-side projection of a plugin (parent + declarative children)
  into Lean ProbeNodeReq maps, exercising multi-fiber parent+child ranks."
  [plugin ord inst-names]
  (let [p-exts (keys (:extends plugin))
        p-reqs (into (set (:requires plugin)) p-exts)
        p-node {:reqs (mapv kw->str p-reqs)
                :provs (mapv kw->str (concat (keys (:provides plugin)) inst-names))
                :targets (mapv kw->str p-exts)
                :order ord :childIndex -1}
        c-nodes (map-indexed
                  (fn [idx child]
                    (let [c-exts (keys (:extends child))
                          c-reqs (into p-reqs (into (set (:requires child)) c-exts))]
                      {:reqs (mapv kw->str c-reqs)
                       :provs (mapv kw->str (keys (:provides child)))
                       :targets (mapv kw->str c-exts)
                       :order ord :childIndex idx}))
                  (:children plugin))]
    (into [p-node] c-nodes)))

(defn- gen-probe-scenario [^Random rng keys-pool]
  (let [n-ext (+ 1 (.nextInt rng 4))
        n-rem (+ 1 (.nextInt rng 3))
        pick-keys (fn [max-k]
                    (vec (distinct (repeatedly (.nextInt rng (inc max-k))
                                               #(nth keys-pool (.nextInt rng (count keys-pool)))))))
        mk-plugin (fn [allow-children?]
                    (let [reqs (set (pick-keys 2))
                          provs (into {} (map (fn [k] [k 1])) (remove reqs (pick-keys 2)))
                          exts (into {} (map (fn [k] [k {:transform identity}])) (remove (set (keys provs)) (pick-keys 2)))
                          n-ch (if allow-children? (.nextInt rng 3) 0)
                          children (mapv (fn [_]
                                           (let [c-reqs (set (pick-keys 2))
                                                 c-provs (into {} (map (fn [k] [k 1])) (remove c-reqs (pick-keys 1)))
                                                 c-exts (into {} (map (fn [k] [k {:transform identity}])) (remove (set (keys c-provs)) (pick-keys 2)))]
                                             {:requires c-reqs :provides c-provs :extends c-exts}))
                                         (range n-ch))]
                      (cond-> {:requires reqs :provides provs :extends exts}
                        (seq children) (assoc :children children))))
        ext-handles
        (into {}
              (map (fn [i]
                     (let [p (mk-plugin true)
                           all-provs (into (set (keys (:provides p))) (mapcat (comp keys :provides) (:children p)))
                           inst-names (vec (remove (into (:requires p) all-provs) (pick-keys 1)))
                           owned (into (into {} (map (fn [k] [k {:base 1 :options (options-for* {})}])) all-provs)
                                       (map (fn [k] [k {:base 1 :options (options-for* {})}])) inst-names)]
                       [(keyword (str "ext" i))
                        {:order (inc i)
                         :plugin p
                         :has-override? false :override nil
                         :installed-names inst-names
                         :owned-decls owned}])))
              (range n-ext))
        live-hs (mapv #(keyword (str "live" %)) (range n-rem))
        live-info
        (into {}
              (map-indexed
                (fn [i h]
                  (let [p (mk-plugin true)
                        old-owned (into {} (map (fn [k] [k {:base 1 :options (options-for* {})}])) (pick-keys 2))]
                    [h {:order (+ n-ext 1 i)
                        :plugin p
                        :has-override? false :override nil
                        :installed-names []
                        :owned-decls old-owned}])))
              live-hs)
        all-handles (merge ext-handles live-info)
        ;; Populate non-empty :cut/:fibers and :actor->handle to exercise root-fiber
        ;; ext-reserved (registry.clj:853-856), child fibers (parent != nil), and live fibers.
        n-root (+ 1 (.nextInt rng 3))
        root-fibers
        (into {}
              (map (fn [i]
                     (let [ks (set (pick-keys 2))]
                       [(keyword (str "root" i))
                        {:phase :inactive :table {} :parent nil
                         :component (core/component #{} ks :e)}])))
              (range n-root))
        child-fibers
        (into {}
              (map (fn [i]
                     (let [ks (set (pick-keys 1))]
                       [(keyword (str "sub" i))
                        {:phase :inactive :table {} :parent :ext-parent
                         :component (core/component #{} ks :e)}])))
              (range (.nextInt rng 3)))
        live-fibers
        (into {}
              (map-indexed
                (fn [i h]
                  (let [ks (set (keys (:provides (:plugin (get live-info h)))))]
                    [(keyword (str "livef" i))
                     {:phase :inactive :table {} :parent nil
                      :component (core/component #{} ks :e)}])))
              live-hs)
        actor->handle (into {} (map-indexed (fn [i h] [(keyword (str "livef" i)) h]) live-hs))
        cut-fibers (merge root-fibers child-fibers live-fibers)
        active-keys (set (pick-keys 3))
        supplied (set (pick-keys 2))
        completed-omitted (set (pick-keys 1))
        cand-specs (mapv (fn [h]
                           (let [info (get live-info h)]
                             [(:plugin info) {} (:order info) nil]))
                         live-hs)
        rem-installers (mapv (fn [h]
                               (let [info (get live-info h)
                                     p (:plugin info)]
                                 {:reqs (into (:requires p) (keys (:extends p)))
                                  :old-owned (set (keys (:owned-decls info)))}))
                             live-hs)
        root-reserved (into #{} (mapcat (comp :provides :component val)) root-fibers)
        ext-reserved (into root-reserved (mapcat (comp keys :owned-decls val)) ext-handles)
        all-nodes (into (vec (mapcat (fn [[_ info]] (plugin->lean-nodes (:plugin info) (:order info) (:installed-names info))) ext-handles))
                        (mapcat (fn [h] (let [info (get live-info h)] (plugin->lean-nodes (:plugin info) (:order info) []))))
                        live-hs)]
    {:state {:cut {:fibers cut-fibers} :handles all-handles :actor->handle actor->handle}
     :active-keys active-keys
     :live-hs live-hs
     :rem-installers rem-installers
     :cand-specs cand-specs
     :supplied supplied
     :completed-omitted completed-omitted
     :lean-prefix {:allNodes all-nodes
                   :activeInProbe (mapv kw->str active-keys)
                   :supplied (mapv kw->str supplied)
                   :externalReserved (mapv kw->str ext-reserved)
                   :completedOmitted (mapv kw->str completed-omitted)
                   :remaining (mapv (fn [{:keys [reqs old-owned]}]
                                      {:reqs (mapv kw->str reqs) :oldOwned (mapv kw->str old-owned)})
                                    rem-installers)}}))

(defn- test-probes! [ask ^Random rng]
  (let [checked (atom 0)
        keys-pool (mapv #(keyword (if (zero? (mod % 3)) "app" nil) (str "k" %)) (range 10))]
    ;; Targeted root-fiber ext-reserved test:
    ;; Inactive root fiber :r0 reserves :root-res (NOT in any handle), while live handle fiber :lf0
    ;; reserves :live-res. Remaining installer cannot invent :root-res, but CAN invent :live-res.
    (let [ext-plugin {:requires #{:root-res} :provides {} :extends {:app/t1 {:transform identity}}}
          ext-plugin2 {:requires #{:live-res} :provides {} :extends {:app/t2 {:transform identity}}}
          live-plugin {:requires #{} :provides {} :extends {}}
          state {:cut {:fibers {:r0 {:phase :inactive :table {} :parent nil
                                     :component (core/component #{} #{:root-res} :e)}
                                :lf0 {:phase :inactive :table {} :parent nil
                                      :component (core/component #{} #{:live-res} :e)}}}
                 :handles {:ext0 {:order 1 :plugin ext-plugin :has-override? false :override nil
                                  :installed-names [] :owned-decls {}}
                           :ext1 {:order 2 :plugin ext-plugin2 :has-override? false :override nil
                                  :installed-names [] :owned-decls {}}
                           :live0 {:order 3 :plugin live-plugin :has-override? false :override nil
                                   :installed-names [] :owned-decls {}}}
                 :actor->handle {:lf0 :live0}}
          probe {:cut {:fibers {}}}
          live-hs [:live0]
          rem-installers [{:reqs #{} :old-owned #{}}]
          cand-specs [[live-plugin {} 3 nil]]
          clj-def (deferred-min-ranks* state probe live-hs rem-installers cand-specs #{} #{})
          clj-map (into {} (map (fn [[k r]] [(kw->str k) r])) clj-def)
          lean-resp (ask {:probe {:allNodes (vec (concat (plugin->lean-nodes ext-plugin 1 [])
                                                         (plugin->lean-nodes ext-plugin2 2 [])
                                                         (plugin->lean-nodes live-plugin 3 [])))
                                  :activeInProbe []
                                  :supplied []
                                  :externalReserved [(kw->str :root-res)]
                                  :completedOmitted []
                                  :remaining [{:reqs [] :oldOwned []}]}})
          lean-map (into {} (:deferred lean-resp))]
      (check-eq! "deferredMinRanks:root-fiber-ext-reserved" lean-map clj-map {:clj clj-def})
      (check-eq! "deferredMinRanks:root-res-blocked" nil (get clj-def :app/t1) {:clj clj-def})
      (check-eq! "deferredMinRanks:live-res-allowed" [2 -1] (get clj-def :app/t2) {:clj clj-def})
      (swap! checked inc))
    (dotimes [trial 40]
      (let [{:keys [state active-keys live-hs rem-installers cand-specs supplied completed-omitted lean-prefix]}
            (gen-probe-scenario rng keys-pool)
            probe-fibers (into {}
                               (map-indexed (fn [i k]
                                              [(keyword (str "pf" i))
                                               {:phase :active :table {k :slot}
                                                :component (core/component #{} #{k} :e) :parent nil}]))
                               active-keys)
            probe {:cut {:fibers probe-fibers}}
            clj-def (deferred-min-ranks* state probe live-hs rem-installers cand-specs supplied completed-omitted)
            clj-map (into {} (map (fn [[k r]] [(kw->str k) r])) clj-def)
            lean-resp (ask {:probe lean-prefix})
            lean-map (into {} (:deferred lean-resp))]
        (check-eq! "deferredMinRanks" lean-map clj-map {:trial trial})
        (swap! checked inc)))
    @checked))

(defn- build-clj-raw-slot [k {:keys [base pred unmodifiable allowRewrite ops]}]
  (let [opts (options-for* {:accepts? (clj-preds pred)
                            :unmodifiable (boolean unmodifiable)
                            :allow-constraint-rewrite (boolean allowRewrite)})
        init (if ((:accepts? opts) base)
               (make-slot* k base opts)
               {:base base :options opts :layers {} :max-rank nil
                :computed (delay (recompute-slot-result* k base opts {}))})]
    (reduce (fn [s op]
              (case (:kind op)
                "remove" (remove-layer* k s (:id op))
                "force" (do (slot-result* s) s)
                (add-layer* k s (op->clj-layer op))))
            init ops)))

(defn- run-check-slot-errors-case!
  [ask label state live-hs rem-installers cand-specs supplied completed-omitted lean-prefix slot-specs]
  (let [probe-fibers (into {}
                           (map-indexed
                             (fn [i {:keys [kw] :as spec}]
                               [(keyword (str "sf" i))
                                {:phase :active :table {kw (build-clj-raw-slot kw spec)}
                                 :component (core/component #{} #{kw} :e) :parent nil}]))
                           slot-specs)
        probe {:cut {:fibers probe-fibers}}
        deferred (deferred-min-ranks* state probe live-hs rem-installers cand-specs supplied completed-omitted)
        clj-passes? (try
                      (check-slot-errors!* probe deferred)
                      true
                      (catch Throwable _ false))
        lean-slots (mapv (fn [{:keys [kw base pred unmodifiable allowRewrite ops]}]
                           {:key (kw->str kw) :base base :pred pred
                            :unmodifiable (boolean unmodifiable)
                            :allowRewrite (boolean allowRewrite) :ops ops})
                         slot-specs)
        lean-resp (ask {:checkSlotErrors (assoc lean-prefix :activeSlots lean-slots)})]
    (check-eq! (str "checkSlotErrors:" label) (:passes lean-resp) clj-passes?
               {:label label :deferred deferred :slots lean-slots})))

(defn- test-check-slot-errors! [ask ^Random rng]
  (let [checked (atom 0)]
    ;; Targeted boundary tests for strict `<` vs `<=`, child ranks, and unranked errors:
    ;; External plugin at order 2 has child 0 requiring :seed (not active, supplied by live installer)
    ;; and targeting :app/target at rank [2 0].
    (let [ext-plugin {:requires #{} :provides {} :extends {}
                      :children [{:requires #{:seed} :provides {} :extends {:app/target {:transform identity}}}]}
          live-plugin {:requires #{} :provides {} :extends {}}
          state {:cut {:fibers {}}
                 :handles {:ext0 {:order 2 :plugin ext-plugin :has-override? false :override nil
                                  :installed-names [] :owned-decls {}}
                           :live0 {:order 3 :plugin live-plugin :has-override? false :override nil
                                   :installed-names [] :owned-decls {:seed {:base 1 :options (options-for* {})}}}}
                 :actor->handle {}}
          live-hs [:live0]
          rem-installers [{:reqs #{} :old-owned #{:seed}}]
          cand-specs [[live-plugin {} 3 nil]]
          lean-prefix {:allNodes (into (plugin->lean-nodes ext-plugin 2 [])
                                       (plugin->lean-nodes live-plugin 3 []))
                       :activeInProbe [(kw->str :app/target)]
                       :supplied []
                       :externalReserved []
                       :completedOmitted []
                       :remaining [{:reqs [] :oldOwned [(kw->str :seed)]}]}]
      ;; (a) Equal-rank error: min-rank = [2 0], error-rank = [2 0] -> MUST REJECT (strict <)!
      (run-check-slot-errors-case!
        ask "equal-rank-reject" state live-hs rem-installers cand-specs #{} #{} lean-prefix
        [{:kw :app/target :base 1 :pred "pos" :unmodifiable false :allowRewrite false
          :ops [{:kind "add" :id "e1" :order 2 :childIndex 0 :tx "zero" :hasRewrite false :rewritePred nil}]}])
      ;; (b) Earlier-rank error: min-rank = [2 0], error-rank = [2 1] -> MUST DEFER!
      (run-check-slot-errors-case!
        ask "earlier-rank-defer" state live-hs rem-installers cand-specs #{} #{} lean-prefix
        [{:kw :app/target :base 1 :pred "pos" :unmodifiable false :allowRewrite false
          :ops [{:kind "add" :id "e1" :order 2 :childIndex 1 :tx "zero" :hasRewrite false :rewritePred nil}]}])
      ;; (c) Later-rank error: min-rank = [2 0], error-rank = [2 -1] -> MUST REJECT!
      (run-check-slot-errors-case!
        ask "later-rank-reject" state live-hs rem-installers cand-specs #{} #{} lean-prefix
        [{:kw :app/target :base 1 :pred "pos" :unmodifiable false :allowRewrite false
          :ops [{:kind "add" :id "e1" :order 2 :childIndex -1 :tx "zero" :hasRewrite false :rewritePred nil}]}])
      ;; (d) Unranked (nil) error even with earlier deferred min-rank [2 0] -> MUST REJECT!
      (run-check-slot-errors-case!
        ask "unranked-error-reject" state live-hs rem-installers cand-specs #{} #{} lean-prefix
        [{:kw :app/target :base 0 :pred "pos" :unmodifiable false :allowRewrite false :ops []}])
      (swap! checked + 4))
    ;; 40 randomized multi-fiber checkSlotErrors trials
    (let [keys-pool (mapv #(keyword (if (even? %) "app" nil) (str "k" %)) (range 8))]
      (dotimes [trial 40]
        (let [{:keys [state active-keys live-hs rem-installers cand-specs supplied completed-omitted lean-prefix]}
              (gen-probe-scenario rng keys-pool)
              slot-specs
              (mapv (fn [k]
                      (let [mode (.nextInt rng 5)]
                        (case mode
                          0 {:kw k :base 1 :pred "pos" :unmodifiable false :allowRewrite false :ops []}
                          1 {:kw k :base 0 :pred "pos" :unmodifiable false :allowRewrite false :ops []}
                          (let [ord (inc (.nextInt rng 7))
                                cidx (- (.nextInt rng 4) 1)]
                            {:kw k :base 1 :pred "pos" :unmodifiable false :allowRewrite false
                             :ops [{:kind "add" :id "err" :order ord :childIndex cidx
                                    :tx (if (= mode 2) "zero" "fail")
                                    :hasRewrite false :rewritePred nil}]}))))
                    active-keys)]
          (run-check-slot-errors-case!
            ask (str "rand-" trial) state live-hs rem-installers cand-specs supplied completed-omitted lean-prefix slot-specs)
          (swap! checked inc))))
    @checked))

;; ---- 4. Compiler.placementValid & Lifecycle.checkChildCycles vs cordis.registry ----

(def ^:private spec-child-keys #{:requires :provides :options :extends})
(def ^:private spec-plugin-keys (into spec-child-keys #{:target :transform :install :replace-accepts? :children}))
(def ^:private spec-option-keys #{:accepts? :unmodifiable :allow-constraint-rewrite})

(defn- spec-ext-valid? [spec]
  (when (map? spec)
    (let [ks (keys spec)]
      (when (every? keyword? ks)
        (let [ops (filter #{:assoc :merge :merge-defaults :conj :transform} ks)]
          (when (= 1 (count ops))
            (let [op (first ops)
                  arg (get spec op)]
              (case op
                :assoc (and (every? #{:assoc} ks) (vector? arg) (= 2 (count arg)))
                :merge (and (every? #{:merge} ks) (map? arg))
                :merge-defaults (and (every? #{:merge-defaults} ks) (map? arg))
                :conj (every? #{:conj} ks)
                :transform (and (every? #{:transform :replace-accepts?} ks)
                                (ifn? arg)
                                (or (nil? (get spec :replace-accepts?))
                                    (ifn? (get spec :replace-accepts?))))))))))))

(defn- spec-options-valid? [opts]
  (and (map? opts)
       (every? spec-option-keys (keys opts))
       (or (not (contains? opts :accepts?)) (ifn? (:accepts? opts)))
       (or (not (contains? opts :unmodifiable)) (boolean? (:unmodifiable opts)))
       (or (not (contains? opts :allow-constraint-rewrite)) (boolean? (:allow-constraint-rewrite opts)))))

(defn- spec-decl-fields-valid? [m allowed-keys]
  (and (map? m)
       ;; Check keys BEFORE any keyword lookup so string-keyed sorted-maps never throw ClassCastException
       (every? allowed-keys (keys m))
       (if (contains? m :requires)
         (let [r (:requires m)] (and (set? r) (every? keyword? r)))
         true)
       (if (contains? m :provides)
         (let [p (:provides m)] (and (map? p) (every? keyword? (keys p))))
         true)
       (if (contains? m :options)
         (let [o (:options m)
               p (:provides m)]
           (and (map? o) (every? keyword? (keys o))
                (every? (fn [[k v]] (and (map? p) (contains? p k) (spec-options-valid? v))) o)))
         true)
       (if (contains? m :extends)
         (let [e (:extends m)]
           (and (map? e)
                (every? (fn [[k v]] (and (keyword? k) (spec-ext-valid? v))) e)))
         true)))

(defn- spec-fields-valid?
  "Independent schema/field predicate (does NOT call cordis.registry/validate-declarative-fields,
  and checks key sets before any keyword lookup so non-keyword sorted-maps never crash)."
  [plugin]
  (boolean
    (and (spec-decl-fields-valid? plugin spec-plugin-keys)
         (if (contains? plugin :children)
           (let [cs (:children plugin)]
             (and (vector? cs)
                  (every? #(spec-decl-fields-valid? % spec-child-keys) cs)))
           true))))

(defn- plugin->lean-spec [plugin]
  (if-not (spec-fields-valid? plugin)
    {:hasTarget false :target nil :hasTransform false :transformValid true
     :replaceAcceptsValid true :hasInstall false :installValid true
     :hasProvides false :hasExtends false :hasChildren false :childrenValid false
     :fieldsValid false :requires [] :provides [] :extendsKeys [] :children []}
    (let [tgt (:target plugin)
          has-tx? (boolean (or (contains? plugin :transform) (contains? plugin :replace-accepts?)))
          children (or (:children plugin) [])]
      {:hasTarget (contains? plugin :target)
       :target (when (keyword? tgt) (kw->str tgt))
       :hasTransform has-tx?
       :transformValid (boolean (if has-tx? (ifn? (:transform plugin)) true))
       :replaceAcceptsValid (boolean (or (nil? (:replace-accepts? plugin)) (ifn? (:replace-accepts? plugin))))
       :hasInstall (boolean (contains? plugin :install))
       :installValid (boolean (if (contains? plugin :install) (ifn? (:install plugin)) true))
       :hasProvides (boolean (contains? plugin :provides))
       :hasExtends (boolean (contains? plugin :extends))
       :hasChildren (boolean (contains? plugin :children))
       :childrenValid true
       :fieldsValid true
       :requires (mapv kw->str (:requires plugin))
       :provides (mapv kw->str (sort (keys (:provides plugin))))
       :extendsKeys (mapv kw->str (sort (keys (:extends plugin))))
       :children (mapv (fn [c]
                         {:requires (mapv kw->str (:requires c))
                          :provides (mapv kw->str (sort (keys (:provides c))))
                          :extendsKeys (mapv kw->str (sort (keys (:extends c))))
                          :hasProvides (boolean (contains? c :provides))
                          :hasExtends (boolean (contains? c :extends))})
                       children)})))

(defn- run-child-cycles-case!
  ([ask label plugin placement]
   (run-child-cycles-case! ask label plugin placement ::any))
  ([ask label plugin placement expected]
   (let [clj-ok? (try
                   (validate-plugin* plugin)
                   (effective-extends* plugin placement)
                   (validate-eff-children* plugin placement)
                   (check-parent-owned-cycle!*
                     (effective-requires* plugin placement)
                     (set (keys (plugin-declared-provisions* plugin))))
                   true
                   (catch clojure.lang.ExceptionInfo _ false))
         has-ov? (contains? placement :override)
         ov (:override placement)
         lean-resp (ask {:childCycles
                         {:plugin (plugin->lean-spec plugin)
                          :hasOverride has-ov?
                          :override (when (and has-ov? (keyword? ov)) (kw->str ov))}})]
     (when-not (= expected ::any)
       (check-eq! (str "descriptor:expected-clj:" label) expected clj-ok? {:label label :plugin plugin})
       (check-eq! (str "descriptor:expected-lean:" label) expected (:acyclic lean-resp) {:label label :lean lean-resp}))
     (check-eq! (str "descriptor+placement+childCycles:" label) (:acyclic lean-resp) clj-ok?
                {:label label :plugin plugin :placement placement :lean lean-resp}))))

(defn- test-child-cycles! [ask ^Random rng]
  (let [checked (atom 0)
        keys-pool (mapv #(keyword (if (zero? (mod % 3)) "app" nil) (str "c" %)) (range 6))]
    ;; Targeted Codex counterexamples with explicit expected booleans:
    ;; 1. Child extending BOTH :a and :b with :target :a, :override :b -> duplicate extension!
    (run-child-cycles-case!
      ask "codex-child-dup-ext"
      {:target :a
       :children [{:provides {:c0 0}
                   :extends {:a {:transform identity} :b {:transform identity}}}]}
      {:override :b} false)
    ;; 2. Parent declarative target extending BOTH :a and :b with :override :b -> duplicate extension!
    (run-child-cycles-case!
      ask "parent-dup-ext"
      {:target :a
       :extends {:a {:transform identity} :b {:transform identity}}}
      {:override :b} false)
    ;; 3. Transform-target plugin colliding with parent :extends under :override :b
    (run-child-cycles-case!
      ask "transform-dup-ext-override"
      {:target :a :transform identity :extends {:b {:transform identity}}}
      {:override :b} false)
    ;; 4. Transform-target plugin duplicating DEFAULT :target in :extends BEFORE override -> rejected by validate-plugin!
    (run-child-cycles-case!
      ask "transform-dup-default-target-even-with-override"
      {:target :a :transform identity :extends {:a {:transform identity}}}
      {:override :b} false)
    ;; 5. Declarative-target plugin with :target :a not extended by parent or any child -> rejected by validate-plugin!
    (run-child-cycles-case!
      ask "declarative-unused-target"
      {:target :a :provides {:out 1}}
      {} false)
    ;; 6. Transform-target plugin: omitted override {} (valid) vs explicit {:override nil} (rejected!)
    (run-child-cycles-case!
      ask "transform-omitted-override"
      {:target :a :transform identity}
      {} true)
    (run-child-cycles-case!
      ask "transform-explicit-nil-override"
      {:target :a :transform identity}
      {:override nil} false)
    ;; 7. Non-keyword string :target on BOTH transform-target and declarative-target plugins -> rejected!
    (run-child-cycles-case!
      ask "transform-string-target"
      {:target "x" :transform identity}
      {} false)
    (run-child-cycles-case!
      ask "declarative-string-target"
      {:target "x" :provides {:out 1}}
      {} false)
    ;; 8. Installer-only, empty :provides {}, invalid callbacks, nil maps, string-keyed sorted-maps
    (run-child-cycles-case!
      ask "install-only-valid"
      {:install (fn [r] (r :out 1))}
      {} true)
    (run-child-cycles-case!
      ask "empty-provides-valid"
      {:provides {}}
      {} true)
    (run-child-cycles-case!
      ask "nil-transform-rejected"
      {:target :a :transform nil}
      {} false)
    (run-child-cycles-case!
      ask "invalid-replace-accepts-rejected"
      {:target :a :transform identity :replace-accepts? 42}
      {} false)
    (run-child-cycles-case!
      ask "nil-children-rejected"
      {:children nil}
      {} false)
    (run-child-cycles-case!
      ask "present-nil-replace-accepts-rejected"
      {:provides {:out 1} :replace-accepts? nil}
      {} false)
    (run-child-cycles-case!
      ask "nil-provides-map-rejected"
      {:provides nil}
      {} false)
    (run-child-cycles-case!
      ask "nested-nil-transform-rejected"
      {:children [{:extends {:a {:transform nil}}}]}
      {} false)
    (run-child-cycles-case!
      ask "sorted-map-string-keys-parent-rejected"
      (sorted-map "provides" {:out 1})
      {} false)
    (run-child-cycles-case!
      ask "sorted-map-string-keys-child-rejected"
      {:children [(sorted-map "provides" {:out 1})]}
      {} false)
    (run-child-cycles-case!
      ask "sorted-map-string-keys-extension-rejected"
      {:extends {:a (sorted-map "transform" identity)}}
      {} false)
    (run-child-cycles-case!
      ask "empty-options-omitted-provides-valid"
      {:options {} :children [{:provides {:out 7}}]}
      {} true)
    ;; 9. Namespaced keyword collision distinction: (keyword nil "app/k") vs (keyword "app" "k")
    (run-child-cycles-case!
      ask "unqualified-slash-vs-namespaced"
      {:children [{:requires #{(keyword "app" "k")}
                   :provides {(keyword nil "app/k") 1}}]}
      {} true)
    ;; 10. Control chars & unpaired UTF-16 surrogate vs '?' (no UTF-8 replacement collision)
    (run-child-cycles-case!
      ask "keyword-tab-and-newline"
      {:children [{:requires #{(keyword "app" "x\ty")}
                   :provides {(keyword "app" "x\ny") 1}}]}
      {} true)
    (run-child-cycles-case!
      ask "unpaired-surrogate-vs-qmark"
      {:children [{:requires #{:app/p?}
                   :provides {(keyword "app" (str "p" (char 0xD800))) 1}}]}
      {} true)
    ;; 11. Namespaced keyword override distinction (:app/a vs :other/a)
    (run-child-cycles-case!
      ask "namespaced-distinct"
      {:target :app/a
       :children [{:provides {:c0 0}
                   :extends {:app/a {:transform identity} :other/a {:transform identity}}}]}
      {:override :app/b} true)
    ;; 12. Non-:transform extension ops (:assoc, :merge, :merge-defaults, :conj) valid & invalid specs
    (run-child-cycles-case!
      ask "non-transform-ops-valid"
      {:target :app/cfg
       :extends {:app/cfg {:merge-defaults {:a {:b 1}}}
                 :app/map {:assoc [:k 2]}
                 :app/m2 {:merge {:x 1}}
                 :app/vec {:conj :item}}
       :children [{:provides {:out 1} :extends {:app/cfg {:assoc [:c 3]}}}]}
      {:override :app/cfg2} true)
    (run-child-cycles-case!
      ask "bad-assoc-arity-rejected"
      {:extends {:app/map {:assoc [:only-key]}}}
      {} false)
    (run-child-cycles-case!
      ask "bad-merge-non-map-rejected"
      {:extends {:app/map {:merge [:not :a :map]}}}
      {} false)
    (run-child-cycles-case!
      ask "bad-merge-defaults-non-map-rejected"
      {:extends {:app/map {:merge-defaults 42}}}
      {} false)
    (run-child-cycles-case!
      ask "multi-op-extension-rejected"
      {:extends {:app/map {:assoc [:k 1] :merge {:k 2}}}}
      {} false)
    (swap! checked + 30)
    ;; 40 randomized tests with 0..3 extensions per child and 0..2 extensions on parent
    (dotimes [trial 40]
      (let [n-ch (+ 1 (.nextInt rng 4))
            children (mapv (fn [i]
                             (let [prov (nth keys-pool i)
                                   reqs (set (repeatedly (.nextInt rng 3) #(nth keys-pool (.nextInt rng 5))))
                                   n-exts (.nextInt rng 4)
                                   ext-ks (distinct (repeatedly n-exts #(nth keys-pool (.nextInt rng 6))))
                                   exts (into {} (map (fn [k] [k {:transform identity}])) ext-ks)]
                               (cond-> {:provides {prov i}}
                                 (seq reqs) (assoc :requires reqs)
                                 (seq exts) (assoc :extends exts))))
                           (range n-ch))
            tgt (when (.nextBoolean rng) (nth keys-pool (.nextInt rng 5)))
            has-tx? (and (some? tgt) (zero? (.nextInt rng 4)))
            p-exts (into {} (map (fn [k] [k {:transform identity}]))
                         (distinct (repeatedly (.nextInt rng 3) #(nth keys-pool (.nextInt rng 6)))))
            ov (when (and tgt (.nextBoolean rng)) (nth keys-pool (.nextInt rng 6)))
            plugin (cond-> {:children children}
                     (seq p-exts) (assoc :extends p-exts)
                     tgt (assoc :target tgt)
                     has-tx? (assoc :transform identity))
            placement (if ov {:override ov} {})]
        (run-child-cycles-case! ask (str "rand-" trial) plugin placement)
        (swap! checked inc)))
    @checked))

;; ---- 4b. Compiler.compilePluginStagesSorted vs cordis.registry/compile-plugin-fiber ----

(defn- walk-program-chain
  "Cycle-safe walk of a compiled stage chain starting at `entry` in `program`,
  returning a vector of {:pc label :action action} maps."
  [program entry]
  (loop [pc entry seen #{} acc []]
    (if-not pc
      acc
      (do
        (when (contains? seen pc)
          (throw (ex-info "Cycle detected in compiled stage chain" {:pc pc :seen seen})))
        (let [{:keys [action next]} (get program pc)]
          (recur next (conj seen pc) (conj acc {:pc pc :action action})))))))

(defn- classify-compiled-fiber
  "Project a compiled Clojure fiber's stage actions into Lean stageOp strings,
  verifying :draw presence on every :instantiate stage and extracting child components."
  [program draws entry n-install]
  (let [steps (walk-program-chain program entry)
        inst-idx (volatile! 0)
        child-comps (volatile! [])
        child-draws (volatile! [])
        ops (mapv (fn [{:keys [pc action]}]
                    (case (first action)
                      :provide (str "provide:" (kw->str (second action)))
                      :operate (str "operate:" (kw->str (second action)))
                      :unit "unit"
                      :instantiate
                      (let [idx @inst-idx
                            comp (second action)
                            draw (get draws pc)]
                        (when-not draw
                          (throw (ex-info "Missing :draw for compiled :instantiate stage" {:pc pc :idx idx})))
                        (vswap! inst-idx inc)
                        (vswap! child-comps conj comp)
                        (vswap! child-draws conj draw)
                        (if (< idx n-install)
                          (str "instantiateInstall:" (kw->str (first (:provides comp))))
                          (str "instantiateDecl:" (- idx n-install))))))
                  steps)]
    {:ops ops :child-comps @child-comps :child-draws @child-draws}))

(defn- run-compile-stages-case! [ask label plugin placement installed-names]
  (let [installed-decls (mapv (fn [k] {:name k :base 1 :options (options-for* {})}) installed-names)
        [st parent-actor comp child-ranks] (compile-plugin-fiber* reg/initial :h 1 plugin placement installed-decls)
        prog (:program st)
        draws (:draws st)
        n-inst (count installed-names)
        {:keys [ops child-comps child-draws]} (classify-compiled-fiber prog draws (:entry comp) n-inst)
        ;; Verify parent-actor and all child draws are kernel-valid keywords, pairwise distinct,
        ;; disjoint from parent-actor, and match child-ranks 0..(total-1)
        _ (check-eq! (str "compileStages:parentActorKeyword:" label)
                     true (keyword? parent-actor) {:label label :parent parent-actor})
        _ (check-eq! (str "compileStages:drawKeywords:" label)
                     true (boolean (every? keyword? child-draws)) {:label label :draws child-draws})
        _ (check-eq! (str "compileStages:distinctDraws:" label)
                     (count child-draws) (count (set child-draws))
                     {:label label :draws child-draws})
        _ (check-eq! (str "compileStages:parentDisjointFromDraws:" label)
                     false (contains? (set child-draws) parent-actor)
                     {:label label :parent parent-actor :draws child-draws})
        expected-ranks (zipmap child-draws (range (count child-draws)))
        _ (check-eq! (str "compileStages:draws:" label) expected-ranks child-ranks {:label label})
        inst-comps (vec (take n-inst child-comps))
        decl-comps (vec (drop n-inst child-comps))
        inst-child-ops (mapv (fn [c] (:ops (classify-compiled-fiber prog draws (:entry c) 0))) inst-comps)
        decl-child-ops (mapv (fn [c] (:ops (classify-compiled-fiber prog draws (:entry c) 0))) decl-comps)
        has-ov? (contains? placement :override)
        ov (:override placement)
        lean-resp (ask {:compileStages
                        {:plugin (plugin->lean-spec plugin)
                         :hasOverride has-ov?
                         :override (when (and has-ov? (keyword? ov)) (kw->str ov))
                         :installed (mapv kw->str installed-names)}})]
    ;; Exact stage-sequence order check (including :operate order after :override!)
    (check-eq! (str "compileStages:parent:" label) (:parent lean-resp) ops {:label label})
    (check-eq! (str "compileStages:installChildren:" label) (:installChildren lean-resp) inst-child-ops {:label label})
    (check-eq! (str "compileStages:declChildren:" label) (:declChildren lean-resp) decl-child-ops {:label label})
    ;; Component declaration check (:requires and :provides on parent and every child!)
    (check-eq! (str "compileStages:parentProvides:" label)
               (set (:parentProvides lean-resp)) (set (map kw->str (:provides comp))) {:label label})
    (check-eq! (str "compileStages:parentRequires:" label)
               (set (:parentRequires lean-resp)) (set (map kw->str (:requires comp))) {:label label})
    (check-eq! (str "compileStages:installChildComps:" label)
               (mapv (fn [k] {:reqs #{} :provs #{(kw->str k)}}) installed-names)
               (mapv (fn [c] {:reqs (set (map kw->str (:requires c)))
                              :provs (set (map kw->str (:provides c)))}) inst-comps)
               {:label label})
    (check-eq! (str "compileStages:declChildProvides:" label)
               (mapv set (:declChildProvides lean-resp))
               (mapv (fn [c] (set (map kw->str (:provides c)))) decl-comps)
               {:label label})
    (check-eq! (str "compileStages:declChildRequires:" label)
               (mapv set (:declChildRequires lean-resp))
               (mapv (fn [c] (set (map kw->str (:requires c)))) decl-comps)
               {:label label})))

(defn- test-compile-stages! [ask ^Random rng]
  (let [checked (atom 0)
        keys-pool (mapv #(keyword (if (even? %) "app" nil) (str "p" %)) (range 10))]
    ;; Targeted cases: single :provides (catches [:provide] -> [:unit] mutation!),
    ;; empty plugin ([:unit] fallback), :operate reordering under :override (:b,:z -> :a,:b),
    ;; transform target + override, mixed parent + :install + :children
    (run-compile-stages-case! ask "single-provide" {:provides {:out 1}} {} [])
    (run-compile-stages-case! ask "empty-unit-fallback" {:requires #{:x}} {} [])
    (run-compile-stages-case!
      ask "override-operate-order"
      {:target :z :extends {:b {:transform identity} :z {:transform identity}}}
      {:override :a} [])
    (run-compile-stages-case! ask "transform-override" {:target :a :transform identity} {:override :b} [:inst0])
    (run-compile-stages-case!
      ask "full-mixed"
      {:target :app/t :provides {:p0 1 :p1 2}
       :extends {:app/t {:transform identity} :e1 {:transform identity}}
       :children [{:provides {:c0 10} :extends {:e2 {:transform identity}}}
                  {:provides {:c1 20 :c2 30}}]}
      {:override :app/t2}
      [:i0 :i1])
    (run-compile-stages-case!
      ask "non-transform-ops"
      {:target :app/cfg
       :provides {:p0 {}}
       :extends {:app/cfg {:merge-defaults {:a 1}} :app/m {:assoc [:k 2]} :app/m2 {:merge {:x 1}} :app/v {:conj :item}}
       :children [{:provides {:c0 []} :extends {:app/v {:conj :child}}}]}
      {:override :app/cfg-alt}
      [:i0])
    (swap! checked + 6)
    ;; 20 randomized valid plugin compilations
    (dotimes [trial 20]
      (let [p-provs (into {} (map (fn [k] [k 1])) (take (.nextInt rng 3) keys-pool))
            p-exts (into {} (map (fn [k] [k {:transform identity}]))
                         (take (.nextInt rng 3) (drop 3 keys-pool)))
            inst-ks (vec (take (.nextInt rng 3) (drop 6 keys-pool)))
            n-ch (.nextInt rng 3)
            children (mapv (fn [i]
                             (let [ck (keyword (str "ch" i))
                                   ce (when (.nextBoolean rng) {(nth keys-pool (+ 3 i)) {:transform identity}})]
                               (cond-> {:provides {ck i}}
                                 ce (assoc :extends ce))))
                           (range n-ch))
            plugin (cond-> {}
                     (seq p-provs) (assoc :provides p-provs)
                     (seq p-exts) (assoc :extends p-exts)
                     (seq children) (assoc :children children))]
        (run-compile-stages-case! ask (str "rand-" trial) plugin {} inst-ks)
        (swap! checked inc)))
    @checked))

;; ---- 5. Lifecycle.cascadeHandles vs cordis.registry/cascade-handles ----

(defn- test-cascade! [ask ^Random rng]
  (let [checked (atom 0)
        keys-pool (mapv #(keyword (if (zero? (mod % 3)) "app" nil) (str "e" %)) (range 8))]
    (dotimes [trial 30]
      (let [n-h (+ 2 (.nextInt rng 6))
            h-ids (mapv #(keyword (str "h" %)) (range n-h))
            owners (zipmap keys-pool (repeatedly (count keys-pool) #(nth h-ids (.nextInt rng n-h))))
            handles (into {}
                          (map-indexed
                            (fn [i h]
                              (let [owned (vec (for [[k o] owners :when (= o h)] k))
                                    installed (vec (filter (fn [_] (.nextBoolean rng)) owned))
                                    targets (set (for [k keys-pool :when (and (not= (get owners k) h) (zero? (.nextInt rng 3)))] k))
                                    legacy? (and (= 1 (count targets)) (zero? (.nextInt rng 2)))
                                    plugin (if legacy?
                                             {:target (first targets) :transform identity}
                                             {:requires #{} :extends (into {} (map (fn [t] [t {:transform identity}])) targets)})]
                                [h {:order (inc i)
                                    :plugin plugin
                                    :owned-decls (into {} (map (fn [k] [k {:base 1 :options (options-for* {})}])) owned)
                                    :installed-names installed
                                    :target-keys targets}])))
                          h-ids)
            root (nth h-ids (.nextInt rng n-h))
            lean-hs (mapv (fn [[h info]]
                            {:id (kw->str h)
                             :owned (mapv kw->str (keys (:owned-decls info)))
                             :installed (mapv kw->str (:installed-names info))
                             :targets (mapv kw->str (:target-keys info))
                             :requires []
                             :active true
                             :legacy (and (contains? (:plugin info) :target)
                                          (not (contains? (:plugin info) :requires)))})
                          handles)]
        (doseq [cascade? [false true]]
          (let [clj-res (try
                          {:ok true :retired (set (map kw->str (cascade-handles* {:handles handles} root cascade?)))}
                          (catch clojure.lang.ExceptionInfo _ {:ok false}))
                lean-raw (ask {:cascade {:handles lean-hs :root (kw->str root) :cascade cascade?}})
                lean-res (if (:ok lean-raw)
                           {:ok true :retired (set (:retired lean-raw))}
                           {:ok false})]
            (check-eq! "cascadeHandles" lean-res clj-res {:trial trial :root root :cascade? cascade?})
            (swap! checked inc)))))
    @checked))

;; ---- 6. Non-:transform Slot ops (:assoc, :merge, :merge-defaults, :conj) ----

(defn- normalize-slot-res [res]
  (if-let [err (:error res)]
    {:ok false :error (classify-clj-err err) :error-rank (:error-rank res)}
    {:ok true :value (:value res) :error-rank nil}))

(defn- run-non-transform-slot-case! [label base opts ops]
  (let [init (make-slot* :k base opts)
        outcome
        (reduce (fn [{:keys [slot]} op]
                  (case (:kind op)
                    :remove {:slot (remove-layer* :k slot (:id op))}
                    :force (do (slot-result* slot) {:slot slot})
                    :add (let [layer (extension-layer* (:id op) :h (:order op) (:child-index op) (:spec op))
                               op-fn (layer-op* :k layer)
                               res (op-fn slot)]
                           (if res
                             {:slot (first res)}
                             (reduced {:declined true :slot slot})))))
                {:slot init} ops)]
    (if (:declined outcome)
      (check-eq! (str "nonTransformSlot:unmodifiable:" label) true (boolean (:unmodifiable opts)) {:label label})
      (let [final-slot (:slot outcome)
            inc-res (normalize-slot-res (slot-result* final-slot))
            ref-res (normalize-slot-res (recompute-slot-result* :k base opts (:layers final-slot)))]
        (check-eq! (str "nonTransformSlot:cache-equiv:" label) ref-res inc-res
                   {:label label :base base :ops ops})
        inc-res))))

(defn- test-non-transform-slots! [^Random rng]
  (let [checked (atom 0)
        any-opts (options-for* {})
        unmod-opts (options-for* {:unmodifiable true})]
    ;; Targeted :assoc, :merge, :merge-defaults (nested), :conj (vector & set), out-of-order + remove
    (let [r (run-non-transform-slot-case!
              "map-ops-out-of-order"
              {:a {:x 1}}
              any-opts
              [{:kind :add :id :l3 :order 3 :child-index -1 :spec {:merge {:b 2 :a {:z 9}}}}
               {:kind :add :id :l1 :order 1 :child-index -1 :spec {:merge-defaults {:a {:x 99 :y 2} :d 4}}}
               {:kind :add :id :l2 :order 2 :child-index -1 :spec {:assoc [:c 3]}}
               {:kind :force}
               {:kind :add :id :l4 :order 4 :child-index -1 :spec {:merge-defaults {:a {:y 88 :w 5} :b 77}}}])]
      (check-eq! "nonTransformSlot:map-value"
                 {:ok true :value {:a {:z 9 :y 88 :w 5} :d 4 :c 3 :b 2} :error-rank nil}
                 r {}))
    ;; Remove l3 -> l1 (:merge-defaults) + l2 (:assoc) + l4 (:merge-defaults) replay cleanly
    (let [r (run-non-transform-slot-case!
              "map-ops-remove"
              {:a {:x 1}}
              any-opts
              [{:kind :add :id :l3 :order 3 :child-index -1 :spec {:merge {:b 2 :a {:z 9}}}}
               {:kind :add :id :l1 :order 1 :child-index -1 :spec {:merge-defaults {:a {:x 99 :y 2} :d 4}}}
               {:kind :add :id :l2 :order 2 :child-index -1 :spec {:assoc [:c 3]}}
               {:kind :remove :id :l3}])]
      (check-eq! "nonTransformSlot:map-remove-value"
                 {:ok true :value {:a {:x 1 :y 2} :d 4 :c 3} :error-rank nil}
                 r {}))
    ;; :conj on vector & set
    (let [r (run-non-transform-slot-case!
              "conj-vector"
              [:a]
              any-opts
              [{:kind :add :id :l2 :order 2 :child-index -1 :spec {:conj :c}}
               {:kind :add :id :l1 :order 1 :child-index -1 :spec {:conj :b}}
               {:kind :add :id :l3 :order 3 :child-index 0 :spec {:conj :d}}])]
      (check-eq! "nonTransformSlot:conj-vector-value"
                 {:ok true :value [:a :b :c :d] :error-rank nil} r {}))
    (let [r (run-non-transform-slot-case!
              "conj-set"
              #{:a}
              any-opts
              [{:kind :add :id :l1 :order 1 :child-index -1 :spec {:conj :b}}
               {:kind :add :id :l2 :order 2 :child-index -1 :spec {:conj :c}}])]
      (check-eq! "nonTransformSlot:conj-set-value"
                 {:ok true :value #{:a :b :c} :error-rank nil} r {}))
    ;; Type mismatch errors & recovery on remove
    (doseq [[lbl base spec] [["assoc-on-int" 1 {:assoc [:k 2]}]
                             ["merge-on-vec" [1 2] {:merge {:k 2}}]
                             ["merge-defaults-on-int" 5 {:merge-defaults {:k 2}}]
                             ["conj-on-int" 5 {:conj :x}]]]
      (let [r (run-non-transform-slot-case!
                lbl base any-opts
                [{:kind :add :id :bad :order 1 :child-index -1 :spec spec}])]
        (check-eq! (str "nonTransformSlot:type-err:" lbl)
                   {:ok false :error "failed" :error-rank [1 -1]} r {}))
      (let [r (run-non-transform-slot-case!
                (str lbl "-recovered") base any-opts
                [{:kind :add :id :bad :order 1 :child-index -1 :spec spec}
                 {:kind :remove :id :bad}])]
        (check-eq! (str "nonTransformSlot:recovered:" lbl)
                   {:ok true :value base :error-rank nil} r {})))
    ;; :unmodifiable declines all four non-:transform kinds via layer-op
    (doseq [[lbl base spec] [["unmod-assoc" {} {:assoc [:k 1]}]
                             ["unmod-merge" {} {:merge {:k 1}}]
                             ["unmod-merge-defaults" {} {:merge-defaults {:k 1}}]
                             ["unmod-conj" [] {:conj 1}]]]
      (run-non-transform-slot-case!
        lbl base unmod-opts
        [{:kind :add :id :u1 :order 1 :child-index -1 :spec spec}]))
    ;; Predicate rejection with :assoc and :conj
    (let [r (run-non-transform-slot-case!
              "assoc-predicate-reject"
              {:n 1}
              (options-for* {:accepts? #(pos? (or (:n %) 0))})
              [{:kind :add :id :l1 :order 1 :child-index -1 :spec {:assoc [:n 0]}}])]
      (check-eq! "nonTransformSlot:pred-reject"
                 {:ok false :error "rejected" :error-rank [1 -1]} r {}))
    (swap! checked + 17)
    ;; 40 randomized sequences mixing :assoc, :merge, :merge-defaults, :conj, :transform, remove, force
    (let [map-ks [:a :b :c :d]]
      (dotimes [trial 40]
        (let [map-mode? (.nextBoolean rng)
              base (if map-mode? {:a 1 :nested {:x 1}} [:seed])
              opts (if map-mode?
                     (options-for* {:accepts? #(and (map? %) (not= (:a %) :bad))
                                    :unmodifiable (zero? (.nextInt rng 8))})
                     (options-for* {:accepts? #(and (vector? %) (<= (count %) 8))
                                    :unmodifiable (zero? (.nextInt rng 8))}))
              n-ops (+ 2 (.nextInt rng 10))
              ops (loop [i 0 live [] used-ranks #{} acc []]
                    (if (= i n-ops)
                      acc
                      (let [roll (.nextInt rng 10)]
                        (cond
                          (and (seq live) (< roll 3))
                          (let [lid (nth live (.nextInt rng (count live)))]
                            (recur (inc i) (vec (remove #{lid} live)) used-ranks
                                   (conj acc {:kind :remove :id lid})))
                          (= roll 3)
                          (recur (inc i) live used-ranks (conj acc {:kind :force}))
                          :else
                          (let [ord (inc (.nextInt rng 20))
                                cidx (- (.nextInt rng 4) 1)
                                rk [ord cidx]]
                            (if (contains? used-ranks rk)
                              (recur (inc i) live used-ranks acc)
                              (let [lid (keyword (str "l" i))
                                    spec (if map-mode?
                                           (case (.nextInt rng 5)
                                             0 {:assoc [(nth map-ks (.nextInt rng 4))
                                                        (if (zero? (.nextInt rng 5)) :bad i)]}
                                             1 {:merge {(nth map-ks (.nextInt rng 4)) i}}
                                             2 {:merge-defaults {:nested {:x 99 (nth map-ks (.nextInt rng 4)) i}
                                                                 :fallback i}}
                                             3 {:transform #(assoc % :t i)}
                                             4 {:conj :wrong-type})
                                           (case (.nextInt rng 3)
                                             0 {:conj i}
                                             1 {:transform #(conj % :tx)}
                                             2 {:assoc [:wrong :type]}))]
                                (recur (inc i) (conj live lid) (conj used-ranks rk)
                                       (conj acc {:kind :add :id lid :order ord :child-index cidx :spec spec})))))))))]
          (run-non-transform-slot-case! (str "rand-" trial) base opts ops)
          (swap! checked inc))))
    @checked))

;; ---- 7. Lifecycle.reload & batch detach-handles conformance ----

(defn- assert-unique-ownership! [label state]
  ;; Every entrypoint key is provided by at most one resident fiber, and no two
  ;; live handles declare ownership of the same key.
  (let [fiber-provs (for [[actor {:keys [component]}] (get-in state [:cut :fibers])
                          k (:provides component)]
                      [k actor])
        handle-provs (for [[h {:keys [owned-decls]}] (:handles state)
                           k (keys owned-decls)]
                       [k h])]
    (check-eq! (str "lifecycle:unique-fiber-provs:" label)
               (count fiber-provs) (count (set (map first fiber-provs)))
               {:fiber-provs fiber-provs})
    (check-eq! (str "lifecycle:unique-handle-provs:" label)
               (count handle-provs) (count (set (map first handle-provs)))
               {:handle-provs handle-provs})))

(defn- test-lifecycle-reload! [^Random rng]
  (let [checked (atom 0)]
    ;; 1. Unmodifiable retention & locking rules (Lifecycle.lean:463-620)
    (let [id "cordis/plugins/conf-unmod"
          h1 (Object.)
          h2 (Object.)
          s0 (-> reg/initial
                 (reg/attach (reg/file-plugin id {:provides {:locked 10 :open 1}
                                                  :options {:locked {:unmodifiable true :accepts? pos-int?}}})
                             h1 {})
                 (reg/attach {:requires #{:dormant-gate} :extends {:locked {:transform inc}}} h2 {}))]
      (assert-unique-ownership! "unmod-init" s0)
      ;; Renewing :locked with identical base/options succeeds even with dormant consumer
      (let [s1 (reg/reload-attachments s0 id
                 (reg/file-plugin id {:provides {:locked 10 :open 2}
                                      :options {:locked {:unmodifiable true :accepts? pos-int?}}}))]
        (assert-unique-ownership! "unmod-renew-same" s1)
        (check-eq! "lifecycle:unmod-renew-val" 2 (reg/binding-value s1 :open) {}))
      ;; Editing :locked base fails and preserves prior state
      (let [failed? (try (reg/reload-attachments s0 id
                           (reg/file-plugin id {:provides {:locked 11 :open 1}
                                                :options {:locked {:unmodifiable true :accepts? pos-int?}}}))
                         false
                         (catch clojure.lang.ExceptionInfo _ true))]
        (check-eq! "lifecycle:unmod-edit-rejected" true failed? {}))
      ;; Locking untargeted :open succeeds; locking targeted :open fails
      (let [s-lock-ok (reg/reload-attachments s0 id
                        (reg/file-plugin id {:provides {:locked 10 :open 1}
                                             :options {:locked {:unmodifiable true :accepts? pos-int?}
                                                       :open {:unmodifiable true}}}))]
        (assert-unique-ownership! "unmod-lock-untargeted" s-lock-ok))
      (let [s-ext (reg/attach s0 {:target :open :transform inc} (Object.) {})
            failed-lock? (try (reg/reload-attachments s-ext id
                                (reg/file-plugin id {:provides {:locked 10 :open 1}
                                                     :options {:locked {:unmodifiable true :accepts? pos-int?}
                                                               :open {:unmodifiable true}}}))
                              false
                              (catch clojure.lang.ExceptionInfo _ true))
            failed-omit? (try (reg/reload-attachments s-ext id
                                (reg/file-plugin id {:provides {:locked 10}
                                                     :options {:locked {:unmodifiable true :accepts? pos-int?}}}))
                              false
                              (catch clojure.lang.ExceptionInfo _ true))]
        (check-eq! "lifecycle:lock-targeted-rejected" true failed-lock? {})
        (check-eq! "lifecycle:omit-targeted-rejected" true failed-omit? {}))
      ;; Omitting untargeted :open succeeds
      (let [s-omitted (reg/reload-attachments s0 id
                        (reg/file-plugin id {:provides {:locked 10}
                                             :options {:locked {:unmodifiable true :accepts? pos-int?}}}))]
        (assert-unique-ownership! "omit-untargeted" s-omitted)
        (check-eq! "lifecycle:omitted-absent" [:locked] (reg/list-entrypoints s-omitted) {})))
    (swap! checked + 6)

    ;; 2. Multi-handle reload legacy target with transitive external provider (P2-6 a & b)
    (let [id "cordis/plugins/conf-legacy-trans"
          h1 (Object.)
          h2 (Object.)
          ext-h (Object.)
          base-s (-> reg/initial
                     (reg/register nil :root 0 {})
                     (reg/attach {:requires #{:gate} :provides {:ext-ep 10}} ext-h {}))
          p-legacy (reg/file-plugin id {:target :root :transform inc
                                        :install (fn [reg] (try (reg :gate true) (catch Exception _ nil)))})
          s-legacy (-> base-s
                       (reg/attach p-legacy h1 {})
                       (reg/attach p-legacy h2 {:override :ext-ep}))]
      (assert-unique-ownership! "legacy-trans-init" s-legacy)
      (check-eq! "lifecycle:legacy-trans-active" 11 (reg/binding-value s-legacy :ext-ep) {})
      ;; (a) Omitting :gate must fail with :inactive instead of silently leaving h2 inactive
      (let [err (try (reg/reload-attachments s-legacy id (reg/file-plugin id {:target :root :transform inc}))
                     nil
                     (catch clojure.lang.ExceptionInfo e (ex-data e)))]
        (check-eq! "lifecycle:legacy-trans-omit-rejected" :inactive (:reason err) {:err err}))
      ;; (b) Starting declarative and reloading into legacy while renewing :gate must succeed
      (let [p-decl (reg/file-plugin id {:target :root :requires #{} :transform inc
                                        :install (fn [reg] (try (reg :gate true) (catch Exception _ nil)))})
            s-decl (-> base-s
                       (reg/attach p-decl h1 {})
                       (reg/attach p-decl h2 {:override :ext-ep}))
            s-switched (reg/reload-attachments s-decl id p-legacy)]
        (assert-unique-ownership! "legacy-trans-switch" s-switched)
        (check-eq! "lifecycle:legacy-trans-switch-active" 11 (reg/binding-value s-switched :ext-ep) {})))
    (swap! checked + 2)

    ;; 3. Batch detach-handles with same-ID parent/child handles (P1-2)
    (let [id "cordis/plugins/conf-batch"
          h1 (Object.)
          h2 (Object.)
          ext (Object.)
          p (reg/file-plugin id {:target :root :transform inc
                                 :install (fn [reg] (try (reg :child 10) (catch Exception _ nil)))})
          s0 (-> reg/initial
                 (reg/register nil :root 0 {})
                 (reg/attach p h1 {})
                 (reg/attach p h2 {:override :child}))]
      ;; Non-cascading batch detach of both same-ID handles succeeds in either order
      (doseq [order [[h1 h2] [h2 h1]]]
        (let [s-det (reg/detach-handles s0 order {:cascade? false})]
          (assert-unique-ownership! "batch-detach-nocascade" s-det)
          (check-eq! "lifecycle:batch-detach-nocascade" [:root] (reg/list-entrypoints s-det) {})
          (check-eq! "lifecycle:batch-detach-handles-empty" {} (:handles s-det) {})))
      ;; Cascading batch detach also succeeds without "Unknown attachment"
      (let [s-casc (reg/detach-handles s0 [h1 h2] {:cascade? true})]
        (assert-unique-ownership! "batch-detach-cascade" s-casc)
        (check-eq! "lifecycle:batch-detach-cascade" [:root] (reg/list-entrypoints s-casc) {}))
      ;; External attachment blocks :cascade? false and cascades cleanly with :cascade? true
      (let [s-ext (reg/attach s0 {:target :child :transform #(* % 2)} ext {})
            blocked? (try (reg/detach-handles s-ext [h1 h2] {:cascade? false}) false
                          (catch clojure.lang.ExceptionInfo _ true))
            s-ext-casc (reg/detach-handles s-ext [h1 h2] {:cascade? true})]
        (check-eq! "lifecycle:batch-detach-ext-blocked" true blocked? {})
        (assert-unique-ownership! "batch-detach-ext-casc" s-ext-casc)
        (check-eq! "lifecycle:batch-detach-ext-casc" [:root] (reg/list-entrypoints s-ext-casc) {})
        (check-eq! "lifecycle:batch-detach-ext-handles-empty" {} (:handles s-ext-casc) {})))
    (swap! checked + 4)

    ;; 4. 20 randomized multi-handle reload cycles preserving unique ownership
    (dotimes [trial 20]
      (let [id (str "cordis/plugins/rand-reload-" trial)
            h1 (Object.)
            h2 (Object.)
            k1 (keyword (str "r1-" trial))
            k2 (keyword (str "r2-" trial))
            s0 (-> reg/initial
                   (reg/register nil k1 1 {:accepts? pos-int?})
                   (reg/register nil k2 1 {:accepts? pos-int?})
                   (reg/attach (reg/file-plugin id {:target k1 :transform inc}) h1 {})
                   (reg/attach (reg/file-plugin id {:target k1 :transform inc}) h2 {:override k2}))
            delta (inc (.nextInt rng 5))
            bad? (zero? (.nextInt rng 3))
            next-p (reg/file-plugin id {:target k1 :transform (if bad? (constantly -1) #(+ % delta))})
            s1 (try (reg/reload-attachments s0 id next-p)
                    (catch clojure.lang.ExceptionInfo _ s0))]
        (assert-unique-ownership! (str "rand-reload-" trial) s1)
        (check-eq! (str "lifecycle:rand-reload-val:" trial)
                   (if bad? 2 (+ 1 delta))
                   (reg/binding-value s1 k2)
                   {:trial trial :bad? bad?})
        (swap! checked inc)))
    @checked))

;; ---- 8. Quiescence measure & stability conformance (CordisHost/Quiescence.lean) ----

(defn- teardown-weight [row]
  (if-not row
    0
    (case (:phase row)
      (:active :reloading) 3
      :unloading 2
      :inactive 1)))

(defn- teardown-measure [actors fibers]
  (reduce + 0 (map #(teardown-weight (get fibers %)) actors)))

(defn- remaining-stages [program pc]
  (loop [cur pc seen #{} n 0]
    (if-not cur
      n
      (do
        (when (contains? seen cur)
          (throw (ex-info "Cycle in compiled program stages" {:pc cur})))
        (recur (:next (get program cur)) (conj seen cur) (inc n))))))

(defn- activation-measure [actors program fibers]
  (reduce (fn [[not-started rem-sum] a]
            (let [row (get fibers a)]
              (cond
                (or (nil? row) (= :inactive (:phase row))) [(inc not-started) rem-sum]
                (= :reloading (:phase row))
                (let [rem (remaining-stages program (:pc row))]
                  (when-not (pos? rem)
                    (throw (ex-info "ReloadingPos violated" {:actor a :pc (:pc row)})))
                  [not-started (+ rem-sum rem)])
                :else [not-started rem-sum])))
          [0 0] actors))

(defn- lex-lt? [[a1 b1] [a2 b2]]
  (or (< a1 a2) (and (= a1 a2) (< b1 b2))))

(defn- assert-quiescent! [ask label state]
  (let [fibers (get-in state [:cut :fibers])
        providers (active-providers* (:cut state))]
    ;; 1. Published active-providers index matches cut exactly.
    (check-eq! (str "quiescence:active-providers:" label) providers (:active-providers state) {})
    ;; 2. No transient phases (:reloading, :unloading) and no retired resident fibers.
    (doseq [[actor {:keys [phase retired? component]}] fibers]
      (check-eq! (str "quiescence:stable-phase:" label) true (contains? #{:active :inactive} phase) {:actor actor :phase phase})
      (check-eq! (str "quiescence:no-retired:" label) false (boolean retired?) {:actor actor})
      ;; 3. No inactive fiber is ready to begin (all requirements already active).
      (when (= :inactive phase)
        (check-eq! (str "quiescence:no-ready-inactive:" label) nil (resolve-view* providers component) {:actor actor})))
    ;; 4. GC kept exact reachable labels matching Lean Program.reachableLabels oracle.
    (let [prog (:program state)
          seeds (into [] (mapcat (fn [[_ {:keys [component pc]}]]
                                   (cond-> [(:entry component)] pc (conj pc))))
                      fibers)
          lean-prog (mapv (fn [[lbl {:keys [action next]}]]
                            {:label (kw->str lbl)
                             :next (when next (kw->str next))
                             :childEntry (when (and (vector? action) (= :instantiate (first action)))
                                           (kw->str (:entry (second action))))})
                          prog)
          lean-reach (set (:labels (ask {:reachable {:prog lean-prog :seeds (mapv kw->str seeds)}})))
          live-keys (set (map kw->str (keys prog)))]
      (check-eq! (str "quiescence:gc-matches-lean-reachable:" label) lean-reach live-keys {:label label}))))

(defn- test-quiescence! [ask ^Random rng]
  (let [checked (atom 0)]
    (dotimes [trial 20]
      (let [teardown-steps (atom 0)
            activate-steps (atom 0)
            phase (volatile! nil)
            actors-u (volatile! nil)
            orig-step step-kernel*
            orig-td quiesce-teardown*
            orig-act quiesce-activate*]
        (with-redefs [reg/quiesce-teardown
                      (fn [st]
                        (vreset! phase :teardown)
                        (vreset! actors-u (vec (keys (get-in st [:cut :fibers]))))
                        (try (orig-td st)
                             (finally (vreset! phase nil))))
                      reg/quiesce-activate
                      (fn [st]
                        (vreset! phase :activate)
                        (vreset! actors-u (vec (distinct (concat (keys (get-in st [:cut :fibers]))
                                                                 (vals (:draws st))))))
                        (try (orig-act st)
                             (finally (vreset! phase nil))))
                      reg/step-kernel
                      (fn step-fn
                        ([st cmd] (step-fn st cmd nil))
                        ([st cmd on-disabled]
                         (let [st' (orig-step st cmd on-disabled)
                               cur-phase @phase]
                           (case cur-phase
                             :teardown
                             (let [m0 (teardown-measure @actors-u (get-in st [:cut :fibers]))
                                   m1 (teardown-measure @actors-u (get-in st' [:cut :fibers]))]
                               (check-eq! (str "quiescence:teardown-decreases:" trial) true (< m1 m0)
                                          {:cmd cmd :m0 m0 :m1 m1})
                               (swap! teardown-steps inc))
                             :activate
                             (let [u (vec (distinct (concat @actors-u (keys (get-in st' [:cut :fibers])))))
                                   _ (vreset! actors-u u)
                                   m0 (activation-measure u (:program st) (get-in st [:cut :fibers]))
                                   m1 (activation-measure u (:program st') (get-in st' [:cut :fibers]))]
                               (check-eq! (str "quiescence:activate-decreases:" trial) true (lex-lt? m1 m0)
                                          {:cmd cmd :m0 m0 :m1 m1})
                               (swap! activate-steps inc))
                             nil)
                           st')))]
          (let [k-root (keyword (str "qr-" trial))
                k-a (keyword (str "qa-" trial))
                k-b (keyword (str "qb-" trial))
                k-c (keyword (str "qc-" trial))
                id (str "cordis/plugins/q-" trial)
                h-a (Object.)
                h-b (Object.)
                h-c (Object.)
                ;; Attach consumers BEFORE providers to exercise dormant -> active chains
                s1 (-> reg/initial
                       (reg/register nil k-root [] {})
                       (reg/attach {:requires #{k-b} :provides {k-c :c} :extends {k-root {:conj :c}}} h-c {})
                       (reg/attach {:requires #{k-a} :provides {k-b :b} :extends {k-root {:conj :b}}
                                    :children [{:requires #{k-c} :extends {k-root {:conj :b-child}}}]} h-b {})
                       (reg/attach (reg/file-plugin id {:provides {k-a :a} :extends {k-root {:conj :a}}
                                                        :install (fn [reg] (reg (keyword (str "qi-" trial)) 1))})
                                   h-a {}))]
            (assert-quiescent! ask (str "after-attach-" trial) s1)
            ;; Hot-reload provider (triggers full teardown cascade + reactivation)
            (let [s2 (reg/reload-attachments s1 id
                       (reg/file-plugin id {:provides {k-a :a2} :extends {k-root {:conj :a2}}
                                            :install (fn [reg] (reg (keyword (str "qi-" trial)) 2))}))]
              (assert-quiescent! ask (str "after-reload-" trial) s2)
              ;; Detach provider (triggers cascading teardown or dormancy)
              (let [s3 (reg/detach s2 h-a {:cascade? (.nextBoolean rng)})]
                (assert-quiescent! ask (str "after-detach-" trial) s3)
                (check-eq! (str "quiescence:observed-steps:" trial)
                           true (and (pos? @teardown-steps) (pos? @activate-steps))
                           {:td @teardown-steps :act @activate-steps})
                (swap! checked inc)))))))
    @checked))

;; ---- 11. Resource & Separation Algebras Differential Conformance (Separation, Drain, Reconcile) ----

(def ^:private clj-entry-preds
  {"any" (fn [_ _] true)
   "nonNil" (fn [_ v] (some? v))
   "nonBad" (fn [_ v] (not= v "bad"))
   "nonEmptyKey" (fn [k _] (not (str/blank? (name k))))})

(defn- decode-kw-str [s]
  (cond
    (str/starts-with? s "kw:") (keyword (subs s 3))
    (str/starts-with? s "ns:")
    (let [body (subs s 3)
          idx (.indexOf ^String body ":")
          ns-len (Integer/parseInt (subs body 0 idx))
          after (subs body (inc idx))
          ns-part (subs after 0 ns-len)
          nm-part (subs after (inc ns-len))]
      (keyword ns-part nm-part))
    :else (keyword s)))

(defn- test-separation! [ask ^Random rng]
  (let [checked (atom 0)
        run-sep!
        (fn [label pred-name base-entries layers]
          (let [opts (options-for* {:ownership :disjoint
                                    :entry-accepts? (clj-entry-preds pred-name)})
                base-map (into {} (map (fn [{:keys [key value]}] [(decode-kw-str key) value])) base-entries)
                slot (make-slot* :slot base-map opts)
                final-slot
                (reduce (fn [s {:keys [id order childIndex isUnique entries]}]
                          (let [m (into {} (map (fn [{:keys [key value]}] [(decode-kw-str key) value])) entries)
                                layer (if isUnique
                                        {:id id :handle :h :order order :child-index childIndex
                                         :kind :merge-unique :values m}
                                        {:id id :handle :h :order order :child-index childIndex
                                         :kind :merge :values m})]
                            (add-layer* :slot s layer)))
                        slot layers)
                clj-res (slot-result* final-slot)
                lean-res (ask {:separation {:target "slot"
                                            :entryPred pred-name
                                            :base base-entries
                                            :layers layers}})]
            (check-eq! (str "separation:ok:" label) (:ok lean-res) (nil? (:error clj-res))
                       {:lean lean-res :clj clj-res})
            (if (:ok lean-res)
              (let [clj-entries (mapv (fn [[k v]] [(kw->str k) v])
                                      (sort (fn [[a _] [b _]]
                                              ((deref (var reg/canonical-key-compare)) a b))
                                            (seq (:value clj-res))))]
                (check-eq! (str "separation:entries:" label) (:entries lean-res) clj-entries {:label label})
                ;; Exercise O(|dom l|) incremental disjoint-slot removal (evalDisjointSlot_remove_exact)
                ;; and verify exact agreement with both Lean and full slot replay.
                (when (seq layers)
                  (let [rm-idx (.nextInt rng (count layers))
                        rm-id (:id (nth layers rm-idx))
                        rem-layers (vec (keep-indexed (fn [i l] (when (not= i rm-idx) l)) layers))
                        after-rm (remove-layer* :slot final-slot rm-id)
                        rm-res (slot-result* after-rm)
                        replay-res (recompute-slot-result* :slot base-map opts (:layers after-rm))
                        lean-rm (ask {:separation {:target "slot"
                                                   :entryPred pred-name
                                                   :base base-entries
                                                   :layers rem-layers}})
                        rm-entries (mapv (fn [[k v]] [(kw->str k) v])
                                         (sort (fn [[a _] [b _]]
                                                 ((deref (var reg/canonical-key-compare)) a b))
                                               (seq (:value rm-res))))]
                    (check-eq! (str "separation:remove-ok:" label) (:ok lean-rm) (nil? (:error rm-res)) {:label label})
                    (check-eq! (str "separation:remove-entries:" label) (:entries lean-rm) rm-entries {:label label})
                    (check-eq! (str "separation:remove-owners:" label) (:owners replay-res) (:owners rm-res) {:label label}))))
              (let [ed (ex-data (:error clj-res))
                    clj-kind (case (:reason ed)
                               :disjoint-op-forbidden "disjointOpForbidden"
                               :invalid-entry "invalidEntry"
                               :key-conflict "keyConflict"
                               (str (:reason ed)))]
                (check-eq! (str "separation:errorKind:" label) (:errorKind lean-res) clj-kind {:lean lean-res :ed ed})
                (check-eq! (str "separation:errorRank:" label) (:errorRank lean-res) (:error-rank clj-res) {:lean lean-res :ed ed})
                (when (:errorKey lean-res)
                  (check-eq! (str "separation:errorKey:" label) (:errorKey lean-res) (kw->str (:key ed)) {:lean lean-res :ed ed}))
                (check-eq! (str "separation:projSlot:" label) "failed" (get-in lean-res [:projectedSlotError :error]) {:lean lean-res})))
            (swap! checked inc)))]
    ;; Targeted decisive regressions from §5.3:
    ;; (1) nil-value collision
    (run-sep! "nil-value-collision" "any"
              [{:key (kw->str :a) :value nil}]
              [{:id "l1" :order 1 :childIndex -1 :isUnique true
                :entries [{:key (kw->str :a) :value "v1"}]}])
    ;; (2) .invalidEntry-before-.keyConflict precedence (bad value on :z, collision on :a!)
    (run-sep! "invalid-before-conflict" "nonBad"
              [{:key (kw->str :a) :value "ok"}]
              [{:id "l1" :order 1 :childIndex -1 :isUnique true
                :entries [{:key (kw->str :a) :value "ok2"}
                          {:key (kw->str :z) :value "bad"}]}])
    ;; (3) canonical keyLt ordering (nil-ns :z < namespaced :a/a)
    (run-sep! "canonical-key-order" "any"
              [{:key (kw->str :a/a) :value "1"} {:key (kw->str :z) :value "2"}]
              [{:id "l1" :order 1 :childIndex -1 :isUnique true
                :entries [{:key (kw->str :a/a) :value "x"} {:key (kw->str :z) :value "y"}]}])
    ;; (4) forbidden non-unique op
    (run-sep! "non-unique-op" "any" []
              [{:id "l1" :order 1 :childIndex -1 :isUnique false
                :entries [{:key (kw->str :k) :value "v"}]}])
    ;; (5) randomized disjoint slot trials + rank-permutation invariance
    (let [kpool [:a :b :c :ns/a :ns/b :z]
          vpool [nil "ok" "bad" "v1"]
          preds ["any" "nonNil" "nonBad"]]
      (dotimes [t 25]
        (let [pred (nth preds (.nextInt rng (count preds)))
              n-layers (+ 1 (.nextInt rng 4))
              ;; Assign unique ranks (matching monotonic attachment order in Cordis) in shuffled order
              ranks (vec (take n-layers (distinct (repeatedly (fn [] [(inc (.nextInt rng 20)) (- (.nextInt rng 3) 1)])))))
              layers (mapv (fn [i]
                             (let [[ord cidx] (nth ranks i)
                                   ks (vec (distinct (repeatedly (inc (.nextInt rng 3))
                                                                 #(nth kpool (.nextInt rng (count kpool))))))]
                               {:id (str "L" i) :order ord :childIndex cidx
                                :isUnique (pos? (.nextInt rng 6))
                                :entries (mapv (fn [k]
                                                 {:key (kw->str k)
                                                  :value (nth vpool (.nextInt rng (count vpool)))})
                                               ks)}))
                           (range n-layers))]
          (run-sep! (str "rand-" t) pred [] layers))))
    @checked))

(defn- clj-phase->lean [ph]
  (case (:tag ph)
    :reserved {:tag "reserved"}
    :aborted-no-alloc {:tag "abortedNoAlloc"}
    :open {:tag "open"}
    :draining {:tag "draining" :deadline (:deadline ph)}
    :quarantined {:tag "quarantined"}
    :stopping {:tag "stopping" :forced (:forced ph)}
    :closed {:tag "closed"}
    :stop-failed {:tag "stopFailed" :err (:err ph)}
    :stop-unknown {:tag "stopUnknown"}))

(defn- clj-gate->lean [g]
  {:incarnation (:incarnation g)
   :phase (clj-phase->lean (:phase g))
   :nextSeq (:next-seq g)
   :extLeases (:ext-leases g)
   :depLeases (:dep-leases g)
   :stopClaims (:stop-claims g)
   :isTerminal (res/gate-terminal? (:phase g))})

(defn- step-clj-drain [g s]
  (case (:op s)
    "activate" (if-let [g' (res/gate-activate g)] [true g' nil] [false g nil])
    "abortUnused" (if-let [g' (res/gate-abort-unused g)] [true g' nil] [false g nil])
    "abortWithPartial" (if-let [g' (res/gate-abort-with-partial g)] [true g' nil] [false g nil])
    "acquireExt" (if-let [[g' seq-no] (res/gate-acquire-ext g)] [true g' seq-no] [false g nil])
    "releaseExt" [true (res/gate-release-ext g (or (:inc s) 0) (or (:seq s) 0)) nil]
    "acquireDep" (if-let [g' (res/gate-acquire-dep g (or (:depInst s) 0))] [true g' nil] [false g nil])
    "releaseDep" [true (res/gate-release-dep g (or (:inc s) 0) (or (:depInst s) 0)) nil]
    "beginDrain" (if-let [g' (res/gate-begin-drain g (or (:deadline s) 0))] [true g' nil] [false g nil])
    "claimNormalStop" (if-let [g' (res/gate-claim-normal-stop g)] [true g' nil] [false g nil])
    "triggerTimeout" (if-let [g' (res/gate-trigger-timeout g (or (:now s) 0))] [true g' nil] [false g nil])
    "completeStop" (let [out (case (:outcome s)
                               "confirmed" {:tag :confirmed}
                               "failed" {:tag :failed :err (or (:err s) "")}
                               {:tag :unknown})]
                     (if-let [g' (res/gate-complete-stop g out)] [true g' nil] [false g nil]))
    "resolveFault" (let [ev (if (= "operatorForceAck" (:evidence s)) :operator-force-ack :adapter-confirmed)]
                     (if-let [g' (res/gate-resolve-fault g ev)] [true g' nil] [false g nil]))
    [false g nil]))

(defn- test-drain! [ask]
  (let [checked (atom 0)
        run-drain!
        (fn [label inc-id tp steps]
          (let [clj-tp (if (= tp "forceDestroy") :force-destroy :quarantine)
                init (res/gate-reserve inc-id clj-tp)
                [final-g trace]
                (reduce (fn [[g tr] s]
                          (let [[acc g' issued] (step-clj-drain g s)]
                            [g' (conj tr {:op (:op s) :accepted acc :issuedSeq issued :gate (clj-gate->lean g')})]))
                        [init []] steps)
                lean-res (ask {:drain {:inc inc-id :timeoutPolicy tp :steps steps}})]
            (check-eq! (str "drain:trace:" label) (:trace lean-res) trace {:label label})
            (check-eq! (str "drain:final:" label) (:final lean-res) (clj-gate->lean final-g) {:label label})
            (swap! checked inc)))]
    ;; Normal graceful drain + stale epoch release ignored
    (run-drain! "graceful-and-stale" 3 "quarantine"
                [{:op "activate"} {:op "acquireExt"} {:op "acquireDep" :depInst 9}
                 {:op "beginDrain" :deadline 100}
                 {:op "claimNormalStop"} ;; must reject while leases held
                 {:op "releaseExt" :inc 99 :seq 0} ;; stale inc ignored!
                 {:op "releaseExt" :inc 3 :seq 0}
                 {:op "releaseDep" :inc 3 :depInst 9}
                 {:op "claimNormalStop"}
                 {:op "completeStop" :outcome "confirmed"}])
    ;; forceDestroy timeout -> releaseExt inside .stopping true (must succeed and stay stopping!)
    (run-drain! "force-destroy-release-inside-stopping" 0 "forceDestroy"
                [{:op "activate"} {:op "acquireExt"} {:op "beginDrain" :deadline 10}
                 {:op "triggerTimeout" :now 5} ;; too early
                 {:op "triggerTimeout" :now 10} ;; enters stopping(forced=true)
                 {:op "releaseExt" :inc 0 :seq 0}
                 {:op "completeStop" :outcome "failed" :err "io"}
                 {:op "resolveFault" :evidence "operatorForceAck"}])
    ;; Quarantine timeout -> late release -> normal stop claim
    (run-drain! "quarantine-then-late-release" 1 "quarantine"
                [{:op "activate"} {:op "acquireExt"} {:op "beginDrain" :deadline 10}
                 {:op "triggerTimeout" :now 10}
                 {:op "claimNormalStop"}
                 {:op "releaseExt" :inc 1 :seq 0}
                 {:op "claimNormalStop"}
                 {:op "completeStop" :outcome "unknown"}
                 {:op "resolveFault" :evidence "adapterConfirmed"}])
    ;; Partial startup failure path
    (run-drain! "abort-with-partial" 2 "quarantine"
                [{:op "abortWithPartial"}
                 {:op "completeStop" :outcome "confirmed"}])
    @checked))

(defn- clj-reconcile->lean [st]
  {:current (mapv (fn [[id inst]] [id inst]) (:current st))
   :store (mapv (fn [[inst rec]]
                  {:inst inst
                   :id (:id rec)
                   :origin (name (:origin rec))
                   :depInsts (mapv (fn [[d di]] [d di]) (:dep-insts rec))
                   :tickets (:tickets rec)
                   :gate (clj-gate->lean (:gate rec))})
                (:store st))
   :ticketLedger (mapv (fn [[tid trec]]
                         {:tid tid
                          :owner (:owner trec)
                          :state (case (:tag (:state trec))
                                   :acquired {:tag "acquired"}
                                   :confirmed-released {:tag "confirmedReleased"}
                                   :release-failed {:tag "releaseFailed" :err (:err (:state trec))}
                                   :release-unknown {:tag "releaseUnknown"})})
                       (:ticket-ledger st))
   :nextInst (:next-inst st)
   :nextTicket (:next-ticket st)})

(defn- req->clj-spec [sr]
  {:owner (or (:owner sr) "owner")
   :adapter (or (:adapter sr) "state-cell")
   :adapter-version (or (:adapterVersion sr) 1)
   :callback-version (or (:callbackVersion sr) 1)
   :config (or (:config sr) "{}")
   :dep-set (vec (or (:depSet sr) []))
   :overlap (if (= "exclusive" (:overlap sr)) :exclusive :overlap-allowed)
   :conflict-key (:conflictKey sr)
   :timeout-policy (if (= "forceDestroy" (:timeoutPolicy sr)) :force-destroy :quarantine)})

(defn- step-clj-reconcile [st s]
  (case (:op s)
    "diffPlan"
    (let [D (mapv (fn [r] [(:id r) (req->clj-spec r)]) (or (:desired s) []))
          dp (res/diff-plan st D)]
      [true st {:affected (:affected dp)
                :toKeep (:to-keep dp)
                :toStop (:to-stop dp)
                :toStart (:to-start dp)
                :directBlockers (:direct-blockers dp)
                :blockerClosure (:blocker-closure dp)
                :branch (if (= :branch-a (:branch dp)) "branchA" "branchB")}])
    "reserve"
    (if-let [sr (:spec s)]
      (if-let [[st' inst] (res/reserve-inst st (:id sr) (req->clj-spec sr))]
        [true st' {:inst inst}]
        [false st nil])
      [false st nil])
    "bindDep"
    (if-let [st' (res/bind-dep st (or (:inst s) 0) (or (:dep s) "") (or (:depInst s) 0))]
      [true st' nil] [false st nil])
    "acquireTicket"
    (if-let [[st' tid] (res/acquire-ticket st (or (:inst s) 0))]
      [true st' {:tid tid}] [false st nil])
    "releaseTicket"
    (let [out (case (:ticketOutcome s)
                "confirmedReleased" {:tag :confirmed-released}
                "releaseFailed" {:tag :release-failed :err (or (:err s) "")}
                "releaseUnknown" {:tag :release-unknown}
                {:tag :acquired})]
      (if-let [st' (res/release-ticket st (or (:inst s) 0) (or (:tid s) 0) out)]
        [true st' nil] [false st nil]))
    "stageReady"
    (if-let [st' (res/stage-ready st (or (:inst s) 0))] [true st' nil] [false st nil])
    "abortUnused"
    (if-let [st' (res/abort-unused-and-release-deps st (or (:inst s) 0))] [true st' nil] [false st nil])
    "abortWithPartial"
    (if-let [st' (res/abort-with-partial-inst st (or (:inst s) 0))] [true st' nil] [false st nil])
    "retireStaged"
    (if-let [st' (res/retire-staged st (or (:inst s) 0) (or (:deadline s) 0))] [true st' nil] [false st nil])
    "publishCommit"
    (let [nc (mapv (fn [{:keys [id inst]}] [id inst]) (or (:newCurrent s) []))]
      (if-let [st' (res/publish-commit st nc (or (:deadline s) 0))] [true st' nil] [false st nil]))
    "withdraw"
    (if-let [st' (res/withdraw-for-close-or-exclusive st (or (:keptIds s) []) (or (:deadline s) 0))]
      [true st' nil] [false st nil])
    "confirmClose"
    (if-let [st' (res/confirm-close-and-release-deps st (or (:inst s) 0) (if (contains? s :confirmed) (:confirmed s) true))]
      [true st' nil] [false st nil])
    "resolveFault"
    (let [ev (if (= "operatorForceAck" (:evidence s)) :operator-force-ack :adapter-confirmed)]
      (if-let [st' (res/resolve-fault-and-release-deps st (or (:inst s) 0) ev)] [true st' nil] [false st nil]))
    "gateStep"
    (let [act (case (:gateAction s)
                "acquireExt" {:tag :acquire-ext}
                "releaseExt" {:tag :release-ext :inc (or (:inst s) 0) :seq (or (:seq s) 0)}
                "claimNormalStop" {:tag :claim-normal-stop}
                "triggerTimeout" {:tag :trigger-timeout :now (or (:now s) 0)}
                "failStop" {:tag :fail-stop :err (or (:err s) "")}
                "unknownStop" {:tag :unknown-stop}
                nil)]
      (if-let [st' (when act (res/gate-step-inst st (or (:inst s) 0) act))]
        [true st' nil] [false st nil]))
    [false st nil]))

(defn- test-reconcile! [ask]
  (let [checked (atom 0)
        run-rec!
        (fn [label steps]
          (let [[final-st trace]
                (reduce (fn [[st tr] s]
                          (let [[acc st' extra] (step-clj-reconcile st s)]
                            [st' (conj tr {:op (:op s) :accepted acc :extra extra :state (clj-reconcile->lean st')})]))
                        [res/reconcile-empty []] steps)
                lean-res (ask {:reconcile {:steps steps}})]
            (check-eq! (str "reconcile:trace:" label) (:trace lean-res) trace {:label label})
            (check-eq! (str "reconcile:final:" label) (:final lean-res) (clj-reconcile->lean final-st) {:label label})
            (swap! checked inc)))]
    ;; 1. First exclusive install into empty store -> Branch A! Then replacement -> Branch B!
    (run-rec! "exclusive-first-install-and-replacement"
              [{:op "diffPlan" :desired [{:id "r1" :overlap "exclusive" :conflictKey "k1"}]}
               {:op "reserve" :spec {:id "r1" :overlap "exclusive" :conflictKey "k1"}}
               {:op "acquireTicket" :inst 0}
               {:op "releaseTicket" :inst 0 :tid 0 :ticketOutcome "confirmedReleased"}
               {:op "stageReady" :inst 0}
               {:op "publishCommit" :newCurrent [{:id "r1" :inst 0}] :deadline 100}
               {:op "diffPlan" :desired [{:id "r1" :overlap "exclusive" :conflictKey "k1" :config "v2"}]}
               ;; Reserve while old is live MUST be rejected!
               {:op "reserve" :spec {:id "r1" :overlap "exclusive" :conflictKey "k1" :config "v2"}}
               ;; Branch B withdraw -> drain -> stop -> reserve v2 -> publish
               {:op "withdraw" :keptIds [] :deadline 100}
               {:op "gateStep" :inst 0 :gateAction "claimNormalStop"}
               {:op "confirmClose" :inst 0 :confirmed true}
               {:op "reserve" :spec {:id "r1" :overlap "exclusive" :conflictKey "k1" :config "v2"}}
               {:op "stageReady" :inst 1}
               {:op "publishCommit" :newCurrent [{:id "r1" :inst 1}] :deadline 200}])
    ;; 2. Dependency pin blocking + atomic ConfirmCloseAndReleaseDeps + ticket conservation
    (run-rec! "dep-pin-and-ticket-conservation"
              [{:op "reserve" :spec {:id "db"}}
               {:op "stageReady" :inst 0}
               {:op "reserve" :spec {:id "svc" :depSet ["db"]}}
               {:op "bindDep" :inst 1 :dep "db" :depInst 0}
               {:op "acquireTicket" :inst 1}
               {:op "stageReady" :inst 1}
               {:op "publishCommit" :newCurrent [{:id "db" :inst 0} {:id "svc" :inst 1}] :deadline 50}
               {:op "withdraw" :keptIds [] :deadline 50}
               ;; db cannot stop while svc holds depLease!
               {:op "gateStep" :inst 0 :gateAction "claimNormalStop"}
               ;; svc stops, but confirmClose MUST reject while ticket 0 unreleased!
               {:op "gateStep" :inst 1 :gateAction "claimNormalStop"}
               {:op "confirmClose" :inst 1 :confirmed true}
               {:op "releaseTicket" :inst 1 :tid 0 :ticketOutcome "confirmedReleased"}
               {:op "confirmClose" :inst 1 :confirmed true}
               ;; Now db's depLease is released and db can close!
               {:op "gateStep" :inst 0 :gateAction "claimNormalStop"}
               {:op "confirmClose" :inst 0 :confirmed true}])
    ;; 3. Partial startup failure + reverse staged sweep
    (run-rec! "partial-start-and-reverse-sweep"
              [{:op "reserve" :spec {:id "a"}}
               {:op "stageReady" :inst 0}
               {:op "reserve" :spec {:id "b" :depSet ["a"]}}
               {:op "bindDep" :inst 1 :dep "a" :depInst 0}
               {:op "abortUnused" :inst 1}
               {:op "retireStaged" :inst 0 :deadline 20}
               {:op "gateStep" :inst 0 :gateAction "claimNormalStop"}
               {:op "confirmClose" :inst 0 :confirmed true}])
    @checked))

(defn -main [exe-path]
  (let [rng (Random. 20261121)]
    (with-lean-oracle exe-path
      (fn [ask]
        (let [c1 (test-reachable! ask rng)
              c2 (test-slots! ask rng)
              c3 (test-probes! ask rng)
              c4 (test-check-slot-errors! ask rng)
              c5 (test-child-cycles! ask rng)
              c6 (test-compile-stages! ask rng)
              c7 (test-cascade! ask rng)
              c8 (test-non-transform-slots! rng)
              c9 (test-lifecycle-reload! rng)
              c10 (test-quiescence! ask rng)
              c11 (test-separation! ask rng)
              c12 (test-drain! ask)
              c13 (test-reconcile! ask)
              total (+ c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13)]
          (println (format "CordisHost conformance passed: reachable=%d, slot=%d, probe=%d, checkSlotErrors=%d, childCycles=%d, compileStages=%d, cascade=%d, nonTransformSlot=%d, lifecycleReload=%d, quiescence=%d, separation=%d, drain=%d, reconcile=%d (total=%d checks, 0 mismatches)"
                           c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 total)))))))
