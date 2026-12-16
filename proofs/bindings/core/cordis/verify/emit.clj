(ns cordis.verify.emit
  "Translate the successful paths of the runtime into Lean relations."
  (:require [clojure.string :as str]
            [cordis.verify.primitives :as prim]
            [cordis.verify.reader :refer [dispatch expect lookup! read-source same-form? unsupported]]))

(def guards
  '{(insertable? state actor param) "sourceInsertable s a param"
    (removable? state actor row) "sourceRemovable s a row"
    (phase? row :inactive) "row.phase = .inactive"
    (phase? row :reloading) "row.phase = .reloading row.pc row.stack row.view"
    (phase? row :active) "row.phase = .active row.stack row.view"
    (phase? row :unloading) "row.phase = .unloading row.stack row.view"
    (valid-view? param) "True"
    (target? (:fibers state) row param) "sourceTarget s.rows row param"
    (target? (:fibers state) row (:view row)) "sourceTarget s.rows row row.view"
    (relied? state actor) "sourceRelied s a"
    (some? (:next hit)) "hit.next ≠ none"
    (nil? (:next hit)) "hit.next = none"
    (contains? (:provides (:component row)) k) "row.component.provides k = true"
    (contains? (:table row) k) "row.table k ≠ none"
    (insertable? state draw k) "sourceInsertable s child k"})

(defn guard [form]
  (case (when (seq? form) (first form))
    and (str "(" (str/join " ∧ " (map guard (rest form))) ")")
    not (do (expect (count form) 2) (str "(¬ " (guard (second form)) ")"))
    (lookup! guards form)))

(def state-expressions
  '{state "s"
    (plant state actor param nil stamp) "plantState s a param none stamp"
    (assoc-in state [:fibers actor :retired?] true) "retireState s a"
    (erase state actor row) "eraseState s a row"
    (begin-state state actor row param) "beginState s a row param"
    (assoc state :fibers (control (:fibers state) actor :unloading nil (:stack row) (:view row)))
    "controlState s a (.unloading row.stack row.view)"
    (unload-state state actor row) "unloadState s (sourceRewind s.rows row.stack) a row row.view"
    (assoc-in state [:fibers actor :table k] x) "writeState s a k (some x)"
    (assoc-in state [:fibers owner :table k] after) "writeState s owner k (some after)"
    (plant state draw k actor stamp) "plantState s child k (some a) stamp"})

(defn move-result [form]
  (if (and (seq? form) (= 'landed (first form)))
    (let [[_ hit actor row stamp phase] form
          tag (lookup! {:reloading ".reloading" :active ".active" :unloading ".unloading"} phase)]
      (expect form (list 'landed 'hit 'actor 'row 'stamp phase))
      (str "t = sourceLanded " hit " a " row " " stamp " " tag))
    (str "t = " (lookup! state-expressions form))))

(defn hit-result [form]
  (when-not (and (vector? form) (= 3 (count form))) (unsupported form))
  (let [[st token outcome] form]
    (str "hit = ⟨" (lookup! state-expressions st) ", "
         (lookup! '{[:unit] ".unit" [:restrict actor k] ".restrict a k"
                    [:operate owner k inverse] ".operate owner k inv" [:retire draw] ".retire child"} token)
         ", (p pc).next " (lookup! '{[:unit] ".unit" [:value x] "(.value x)" [:value outcome] "(.value outcome)"
                                     [:child draw] "(.child child)"} outcome) "⟩")))

(defn path [form result]
  (case (when (seq? form) (first form))
    when (do (expect (count form) 3) (str (guard (second form)) " ∧ " (path (last form) result)))
    when-let
    (let [[_ binding & body] form]
      (cond
        (same-form? binding '[hit (landing program state actor row stamp param)])
        (do (expect (count body) 1)
            (str "∃ hit, SourceLanding p s a row.pc row stamp param hit ∧ " (path (first body) result)))
        (same-form? binding '[[owner before] (binding-at (:fibers state) actor row k)])
        (do (expect (count body) 1)
            (str "∃ owner before, location s.rows a k = some (owner, before) ∧ " (path (first body) result)))
        :else (unsupported form)))
    let
    (let [[_ binding check] form
          [_ shape unpack] check]
      (expect (count form) 3)
      (expect binding '[reply (x before)])
      (expect [(seq? check) (first check) (count check) shape]
              '[true when 3 (and (vector? reply) (= 3 (count reply)) (fn? (second reply)))])
      (expect (seq? unpack) true)
      (expect (take 2 unpack) '(let [[after inverse outcome] reply]))
      (expect (count unpack) 3)
      (str "∃ after inv outcome, x before = .ok (after, inv, outcome) ∧ " (path (last unpack) result)))
    (result form)))

(def action-args {:unit "" :provide " k x" :operate " k x" :instantiate " k"})
(def command-args
  {:insert "a param" :retire "a" :remove "a" :begin "a param" :iter "a param"
   :finish "a param" :divert "a" :divert-land "a param" :leave "a" :unload "a"})

(defn emit-stages [defs]
  (let [[args binding] (get defs 'perform)]
    (expect args '[state actor row stamp draw action])
    (expect (seq? binding) true)
    (expect (take 2 binding) '(let [[op k x] action]))
    (expect (count binding) 3)
    (str "def SourceLanding (p : Program V) (s : State V) (a pc : Id) (row : Row V) (stamp : Nat) (draw : Option Id) (hit : Hit V) : Prop :=\n  match (p pc).action with\n"
         (str/join "\n"
           (for [[tag form] (dispatch (last binding) 'op (set (keys action-args)) nil)]
             (str "  | ." (name tag) (action-args tag) " => "
                  (when (= tag :instantiate) "∃ child, draw = some child ∧ ")
                  (path form hit-result)))))))

(defn emit-landed [defs]
  (let [[args form] (get defs 'landed)]
    (expect args '[hit actor row stamp phase])
    (expect (seq? form) true)
    (expect (count form) 4)
    (expect (take 3 form) '(assoc (:state hit) :fibers))
    (let [ctrl (nth form 3)
          [op rows actor phase pc stack view] ctrl]
      (expect [op rows actor phase pc view]
              '[control (:fibers (:state hit)) actor phase (when (= phase :reloading) (:next hit)) (:view row)])
      (expect (count ctrl) 7)
      (let [word (lookup! '{(cons [stamp (:undo hit)] (:stack row)) "(⟨hit.undo, stamp⟩ :: row.stack)"
                            (:stack row) "row.stack" () "[]"} stack)]
        (str "inductive LandPhase where | reloading | active | unloading\n"
             "def sourceLanded (hit : Hit V) (a : Id) (row : Row V) (stamp : Nat) (phase : LandPhase) : State V :=\n"
             "  controlState hit.state a (match phase with\n"
             "    | .reloading => .reloading (hit.next.getD default) " word " row.view\n"
             "    | .active => .active " word " row.view\n    | .unloading => .unloading " word " row.view)")))))

(defn emit-moves [defs]
  (let [[args body] (get defs 'move)]
    (expect args '[rule program state actor row stamp param])
    (str "def SourceMove (p : Program V) (s : State V) (stamp : Nat) (cmd : Command) (t : State V) : Prop :=\n  match cmd with\n"
         (str/join "\n"
           (for [[tag expr] (dispatch body 'rule (set (keys command-args)) nil)]
             (str "  | ." (if (= :divert-land tag) "divertLand" (name tag)) " " (command-args tag) " => "
                  (when-not (= tag :insert) "∃ row, s.rows a = some row ∧ ")
                  (path expr move-result)))))))

(defn check-boundary [defs]
  ;; These wrappers give meaning to the typed inputs, outcomes and clock of
  ;; the extracted case expressions. Reject a different calling convention.
  (expect (get defs 'initial) '[{:time 0 :fibers {} :provided #{} :relied-by {} :children {}}])
  (expect (defs 'component)
          '[[requires provides entry]
            (let [c {:requires requires :provides provides :entry entry}] (when (valid-component? c) c))])
  (expect (defs 'valid-command?)
          '[[command]
            (and (vector? command)
                 (let [[rule actor draw] command size (count command)]
                   (and (keyword? actor)
                        (case rule
                          (:insert :begin) (= size 3)
                          (:retire :remove :divert :leave :unload) (= size 2)
                          (:iter :finish :divert-land)
                          (or (= size 2) (and (= size 3) (or (nil? draw) (keyword? draw))))
                          false))))])
  (expect (defs 'step)
          '[[program state command]
            (when (valid-command? command)
              (let [[rule actor param] command stamp (inc' (:time state)) row (get (:fibers state) actor)]
                (when (or (= rule :insert) (some? row))
                  (when-let [next-state (move rule program state actor row stamp param)]
                    (assoc next-state :time stamp)))))])
  (expect (defs 'landing)
          '[[program state actor row stamp draw]
            (when-let [{:keys [action next]} (get program (:pc row))]
              (when (valid-action? action)
                (when-let [[after undo outcome] (perform state actor row stamp draw action)]
                  (let [pc (if (fn? next) (next outcome) next)]
                    (when (or (nil? pc) (keyword? pc)) {:state after :undo undo :next pc})))))]))

(defn -main [source dest]
  (let [defs (read-source source)]
    (expect (set (keys defs))
            '#{initial component step valid-command? move insertable? target? relied? removable? phase?
               add-rel drop-rel add-reliers drop-reliers plant erase control begin-state unload-state
               landed landing perform recover binding-at valid-view? valid-action? valid-component?})
    (check-boundary defs)
    (spit dest (str "import Landing\n\nnamespace CordisClojure\nopen Cordis Cordis.Repairs\nvariable {V : Type}\n\n"
                  (prim/emit defs) "\n\n" (emit-stages defs) "\n\n" (emit-landed defs) "\n\n" (emit-moves defs) "\n\nend CordisClojure\n"))))
