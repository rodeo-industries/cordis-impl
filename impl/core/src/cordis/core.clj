(ns cordis.core
  "The nine guarded Cordis rules on persistent values. A program maps code
  labels to instructions. step is a partial function from a cut and a command
  to the next cut. All application callbacks must be pure.")

(def initial {:time 0 :fibers {} :provided #{} :relied-by {} :children {}})

(defn- valid-component? [c]
  (and (map? c) (= 3 (count c)) (keyword? (:entry c)) (set? (:requires c)) (set? (:provides c))
       (every? keyword? (:requires c)) (every? keyword? (:provides c))))

(defn component
  "Declare the keys required and reserved by a fiber and its first code label."
  [requires provides entry]
  (let [c {:requires requires :provides provides :entry entry}]
    (when (valid-component? c) c)))

(defn- add-rel [m k v]
  (update m k (fn [s] (conj (or s #{}) v))))

(defn- drop-rel [m k v]
  (let [s (disj (get m k) v)]
    (if (seq s) (assoc m k s) (dissoc m k))))

(defn- add-reliers [relied-by actor reqs view]
  (reduce (fn [m k]
            (let [p (get view k)]
              (if (not= p actor) (add-rel m p actor) m)))
          relied-by reqs))

(defn- drop-reliers [relied-by actor reqs view]
  (reduce (fn [m k]
            (let [p (get view k)]
              (if (not= p actor) (drop-rel m p actor) m)))
          relied-by reqs))

(defn- insertable? [state name c]
  (and (keyword? name) (valid-component? c)
       (not (contains? (:fibers state) name))
       (not-any? (:provided state) (:provides c))))

(defn- plant [state name c parent stamp]
  (let [rows (assoc (:fibers state) name
                    {:component c :parent parent :birth stamp :table {}
                     :retired? false :phase :inactive :stack () :view nil :pc nil})
        provided (into (:provided state) (:provides c))
        children (if parent (add-rel (:children state) parent name) (:children state))]
    (assoc state :fibers rows :provided provided :children children)))

(defn- erase [state name row]
  (let [rows (dissoc (:fibers state) name)
        provided (reduce disj (:provided state) (:provides (:component row)))
        parent (:parent row)
        children (if parent (drop-rel (:children state) parent name) (:children state))]
    (assoc state :fibers rows :provided provided :children children)))

(defn- valid-view? [view]
  (and (map? view) (every? keyword? (keys view)) (every? keyword? (vals view))))

(defn- target? [rows row view]
  (and (not (:retired? row))
       (every? (fn [key]
                 (when-let [provider (get rows (get view key))]
                   (and (= :active (:phase provider)) (contains? (:table provider) key))))
               (:requires (:component row)))))

(defn- relied? [state name]
  (contains? (:relied-by state) name))

(defn- removable? [state name row]
  (and (:retired? row) (= :inactive (:phase row)) (empty? (:table row))
       (not (contains? (:children state) name))))

(defn- phase? [row phase] (= phase (:phase row)))

(defn- control [rows name phase pc stack view]
  (update rows name assoc :phase phase :pc pc :stack stack :view view))

(defn- begin-state [state actor row param]
  (assoc state
         :fibers (control (:fibers state) actor :reloading (:entry (:component row)) () param)
         :relied-by (add-reliers (:relied-by state) actor (:requires (:component row)) param)))

(defn- binding-at [rows actor row key]
  (let [{:keys [provides requires]} (:component row)
        owner (cond (contains? provides key) actor
                    (contains? requires key) (get (:view row) key))]
    (when-let [binding (find (:table (get rows owner)) key)]
      [owner (val binding)])))

(defn- valid-action? [action]
  (and (vector? action)
       (let [[op k x] action
             size (count action)]
         (case op
           :unit (= 1 size)
           :provide (and (= 3 size) (keyword? k))
           :operate (and (= 3 size) (keyword? k) (fn? x))
           :instantiate (= 2 size)
           false))))

(defn- perform [state actor row stamp draw action]
  (let [[op k x] action]
    (case op
      :unit [state [:unit] [:unit]]
      :provide
      (when (and (contains? (:provides (:component row)) k) (not (contains? (:table row) k)))
        [(assoc-in state [:fibers actor :table k] x) [:restrict actor k] [:value x]])
      :operate
      (when-let [[owner before] (binding-at (:fibers state) actor row k)]
        (let [reply (x before)]
          (when (and (vector? reply) (= 3 (count reply)) (fn? (second reply)))
            (let [[after inverse outcome] reply]
              [(assoc-in state [:fibers owner :table k] after) [:operate owner k inverse] [:value outcome]]))))
      :instantiate
      (when (insertable? state draw k)
        [(plant state draw k actor stamp) [:retire draw] [:child draw]])
      nil)))

(defn- landing [program state actor row stamp draw]
  (when-let [{:keys [action next]} (get program (:pc row))]
    (when (valid-action? action)
      (when-let [[after undo outcome] (perform state actor row stamp draw action)]
        (let [pc (if (fn? next) (next outcome) next)]
          (when (or (nil? pc) (keyword? pc))
            {:state after :undo undo :next pc}))))))

(defn- landed [hit actor row stamp phase]
  (assoc (:state hit)
         :fibers (control (:fibers (:state hit)) actor phase (when (= phase :reloading) (:next hit))
                          (cons [stamp (:undo hit)] (:stack row)) (:view row))))

(defn- recover [rows [stamp [op owner k inverse]]]
  (case op
    :unit rows
    :restrict (if (contains? rows owner) (update-in rows [owner :table] dissoc k) rows)
    :operate (if-let [binding (find (:table (get rows owner)) k)]
               (assoc-in rows [owner :table k] (inverse (val binding))) rows)
    :retire (if (= stamp (:birth (get rows owner))) (assoc-in rows [owner :retired?] true) rows)))

(defn- unload-state [state actor row]
  (assoc state
         :fibers (control (reduce recover (:fibers state) (:stack row)) actor :inactive nil () nil)
         :relied-by (drop-reliers (:relied-by state) actor (:requires (:component row)) (:view row))))

;; This case expression is also read by the development proof. Its branches
;; select guards, landings and successor constructors directly.
(defn- move [rule program state actor row stamp param]
  (case rule
    :insert (when (insertable? state actor param) (plant state actor param nil stamp))
    :retire (assoc-in state [:fibers actor :retired?] true)
    :remove (when (removable? state actor row) (erase state actor row))
    :begin (when (and (phase? row :inactive) (valid-view? param) (target? (:fibers state) row param))
             (begin-state state actor row param))
    :iter (when (and (phase? row :reloading) (target? (:fibers state) row (:view row)))
            (when-let [hit (landing program state actor row stamp param)]
              (when (some? (:next hit)) (landed hit actor row stamp :reloading))))
    :finish (when (and (phase? row :reloading) (target? (:fibers state) row (:view row)))
              (when-let [hit (landing program state actor row stamp param)]
                (when (nil? (:next hit)) (landed hit actor row stamp :active))))
    :divert (when (and (phase? row :reloading) (not (target? (:fibers state) row (:view row))))
              (assoc state :fibers (control (:fibers state) actor :unloading nil (:stack row) (:view row))))
    :divert-land (when (and (phase? row :reloading) (not (target? (:fibers state) row (:view row))))
                   (when-let [hit (landing program state actor row stamp param)]
                     (landed hit actor row stamp :unloading)))
    :leave (when (and (phase? row :active) (not (target? (:fibers state) row (:view row))))
             (assoc state :fibers (control (:fibers state) actor :unloading nil (:stack row) (:view row))))
    :unload (when (and (phase? row :unloading) (not (relied? state actor)))
              (unload-state state actor row))
    nil))

(defn- valid-command? [command]
  (and (vector? command)
       (let [[rule actor draw] command
             size (count command)]
         (and (keyword? actor)
              (case rule
                (:insert :begin) (= size 3)
                (:retire :remove :divert :leave :unload) (= size 2)
                (:iter :finish :divert-land)
                (or (= size 2) (and (= size 3) (or (nil? draw) (keyword? draw))))
                false)))))

(defn step
  "Apply one explicit command to an immutable state. Actors, keys and code
  labels are keywords. Returns the new state or nil when the rule is disabled.
  Retire and remove take the actor's name. An allocation takes a child
  name as its draw. :divert cancels and :divert-land retains a completed stage."
  [program state command]
  (when (valid-command? command)
    (let [[rule actor param] command
          stamp (inc' (:time state))
          row (get (:fibers state) actor)]
      (when (or (= rule :insert) (some? row))
        (when-let [next-state (move rule program state actor row stamp param)]
          (assoc next-state :time stamp))))))
