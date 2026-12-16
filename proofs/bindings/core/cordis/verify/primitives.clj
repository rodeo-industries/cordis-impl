(ns cordis.verify.primitives
  "The typed collection fragment used by the kernel's guards and undo code."
  (:require [clojure.string :as str]
            [cordis.verify.reader :refer [dispatch expect lookup! unsupported]]))

(def tests
  '{(keyword? name) "(CheckedId a)" (valid-component? c) "(CheckedDecl d)"
    (contains? (:fibers state) name) "(s.rows a ≠ none)"
    (not-any? (:provided state) (:provides c)) "(∀ k, d.provides k = true → ¬ s.provided k)"
    (:retired? row) "(row.retired = true)"
    (= :inactive (:phase row)) "(row.phase = .inactive)"
    (empty? (:table row)) "(∀ k, row.table k = none)"
    (contains? (:relied-by state) name) "(∃ c, s.reliedBy a c)"
    (contains? (:children state) name) "(∃ c, s.children a c)"
    (= :active (:phase provider)) "provider.phase.available"
    (contains? (:table provider) key) "(provider.table key ≠ none)"})

(defn predicate [form]
  (if (contains? tests form)
    (lookup! tests form)
    (let [[op arg domain] form]
      (expect (seq? form) true)
      (case op
        and (str "(" (str/join " ∧ " (map predicate (rest form))) ")")
        not (do (expect (count form) 2) (str "(¬ " (predicate arg) ")"))
        when-let
        (let [binding (lookup! '{[provider (get rows (get view key))]
                                 "∃ provider, (routes key).bind s = some provider ∧ "} arg)]
          (expect (count form) 3)
          (str "(" binding (predicate domain) ")"))
        every?
        (let [[f params body] arg
              binder (lookup! '{[every? [key] (:requires (:component row))]
                                "∀ key, row.component.requires key = true → "}
                              [op params domain])]
          (expect [(seq? arg) f (count arg) (count form)] [true 'fn 3 3])
          (str "(" binder (predicate body) ")"))
        (unsupported form)))))

(defn emit-guard [defs id args header]
  (let [[actual body :as definition] (defs id)]
    (expect (count definition) 2)
    (expect actual args)
    (str "def " header " : Prop :=\n  " (predicate body))))

(defn recover-expr [form]
  (cond
    (= 'if (first (when (seq? form) form)))
    (let [[_ check yes no] form]
      (expect (count form) 4)
      (str "(if " (lookup! '{(contains? rows owner) "(s owner).isSome"
                             (= stamp (:birth (get rows owner))) "birth s owner = some capture.index"}
                           check) " then " (recover-expr yes) " else " (recover-expr no) ")"))
    (= 'if-let (first (when (seq? form) form)))
    (let [[_ binding yes no] form]
      (expect (count form) 4)
      (expect binding '[binding (find (:table (get rows owner)) k)])
      (str "(match (s owner).bind (·.table k) with | some old => " (recover-expr yes)
           " | none => " (recover-expr no) ")"))
    :else
    (lookup! '{rows "s" (update-in rows [owner :table] dissoc k) "write s owner k none"
               (assoc-in rows [owner :table k] (inverse (val binding))) "write s owner k (some (inv old))"
               (assoc-in rows [owner :retired?] true) "retire s owner"} form)))

(defn emit-recover [defs]
  (let [[args body] (defs 'recover)
        names {:unit "" :restrict " owner k" :operate " owner k inv" :retire " owner"}]
    (expect args '[rows [stamp [op owner k inverse]]])
    (str "def sourceRecover (s : Rows V) (capture : Capture V) : Rows V :=\n  match capture.token with\n"
         (str/join "\n" (for [[tag form] (dispatch body 'op (set (keys names)) :no-default)]
                          (str "  | ." (name tag) (names tag) " => " (recover-expr form))))
         "\n\ndef sourceRewind (s : Rows V) (word : List (Capture V)) := word.foldl sourceRecover s")))

(defn check-layout [defs]
  ;; The representation bridge identifies these exact persistent-map and secondary-index
  ;; operations with the state constructors in Storage.lean and owner selector in Landing.lean.
  (expect (defs 'valid-component?)
          '[[c] (and (map? c) (= 3 (count c)) (keyword? (:entry c)) (set? (:requires c)) (set? (:provides c))
                     (every? keyword? (:requires c)) (every? keyword? (:provides c)))])
  (expect (defs 'valid-view?)
          '[[view] (and (map? view) (every? keyword? (keys view)) (every? keyword? (vals view)))])
  (expect (defs 'valid-action?)
          '[[action] (and (vector? action)
                          (let [[op k x] action size (count action)]
                            (case op
                              :unit (= 1 size)
                              :provide (and (= 3 size) (keyword? k))
                              :operate (and (= 3 size) (keyword? k) (fn? x))
                              :instantiate (= 2 size)
                              false)))])
  (expect (defs 'add-rel)
          '[[m k v] (update m k (fn [s] (conj (or s #{}) v)))])
  (expect (defs 'drop-rel)
          '[[m k v] (let [s (disj (get m k) v)] (if (seq s) (assoc m k s) (dissoc m k)))])
  (expect (defs 'add-reliers)
          '[[relied-by actor reqs view]
            (reduce (fn [m k] (let [p (get view k)] (if (not= p actor) (add-rel m p actor) m)))
                    relied-by reqs)])
  (expect (defs 'drop-reliers)
          '[[relied-by actor reqs view]
            (reduce (fn [m k] (let [p (get view k)] (if (not= p actor) (drop-rel m p actor) m)))
                    relied-by reqs)])
  (expect (defs 'plant)
          '[[state name c parent stamp]
            (let [rows (assoc (:fibers state) name
                              {:component c :parent parent :birth stamp :table {}
                               :retired? false :phase :inactive :stack () :view nil :pc nil})
                  provided (into (:provided state) (:provides c))
                  children (if parent (add-rel (:children state) parent name) (:children state))]
              (assoc state :fibers rows :provided provided :children children))])
  (expect (defs 'erase)
          '[[state name row]
            (let [rows (dissoc (:fibers state) name)
                  provided (reduce disj (:provided state) (:provides (:component row)))
                  parent (:parent row)
                  children (if parent (drop-rel (:children state) parent name) (:children state))]
              (assoc state :fibers rows :provided provided :children children))])
  (expect (defs 'control)
          '[[rows name phase pc stack view]
            (update rows name assoc :phase phase :pc pc :stack stack :view view)])
  (expect (defs 'begin-state)
          '[[state actor row param]
            (assoc state
                   :fibers (control (:fibers state) actor :reloading (:entry (:component row)) () param)
                   :relied-by (add-reliers (:relied-by state) actor (:requires (:component row)) param))])
  (expect (defs 'unload-state)
          '[[state actor row]
            (assoc state
                   :fibers (control (reduce recover (:fibers state) (:stack row)) actor :inactive nil () nil)
                   :relied-by (drop-reliers (:relied-by state) actor (:requires (:component row)) (:view row)))])
  (expect (defs 'phase?) '[[row phase] (= phase (:phase row))])
  (expect (defs 'binding-at)
          '[[rows actor row key]
            (let [{:keys [provides requires]} (:component row)
                  owner (cond (contains? provides key) actor
                              (contains? requires key) (get (:view row) key))]
              (when-let [binding (find (:table (get rows owner)) key)] [owner (val binding)]))]))

(defn emit [defs]
  (check-layout defs)
  (str/join "\n\n"
    ["inductive CheckedId : Id → Prop where | intro (a : Id) : CheckedId a"
     "inductive CheckedDecl : Decl → Prop where | intro (d : Decl) : CheckedDecl d"
     (emit-guard defs 'insertable? '[state name c] "sourceInsertable (s : State V) (a : Id) (d : Decl)")
     (emit-guard defs 'target? '[rows row view] "sourceRouteTarget (s : Rows V) (row : Row V) (routes : Id → Option Id)")
     "def sourceTarget (s : Rows V) (row : Row V) (v : View) := sourceRouteTarget s row (fun k => some (v k))"
     (emit-guard defs 'relied? '[state name] "sourceRelied (s : State V) (a : Id)")
     (emit-guard defs 'removable? '[state name row] "sourceRemovable (s : State V) (a : Id) (row : Row V)")
     (emit-recover defs)]))
