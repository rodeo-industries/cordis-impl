(ns cordis.core-test
  (:require [clojure.test :refer [deftest is run-tests testing]]
            [cordis.core :as c]))

(def unit-code {:done {:action [:unit]}})
(def empty-decl (c/component #{} #{} :done))

(defn advance [program start & commands]
  (reduce (fn [s cmd] (or (c/step program s cmd)
                          (throw (ex-info "Unexpected disabled test command" {:cmd cmd :cut s}))))
          start commands))

(defn row [s a] (get (:fibers s) a))
(defn table [s a] (:table (row s a)))
(deftest declarations-and-incarnations
  (is (= '#{initial component step} (set (keys (ns-publics 'cordis.core)))))
  (is (nil? (c/component [] #{} :done)))
  (let [d (c/component #{} #{:one/x} :done)
        first-cut (advance {} c/initial [:insert :a d])
        retired (advance {} first-cut [:retire :a] [:retire :a])
        removed (advance {} retired [:remove :a])
        replacement (advance {} removed [:insert :a d])]
    (is (= 1 (:birth (row first-cut :a))))
    (is (= 5 (:birth (row replacement :a))))
    (is (= {} (:fibers c/initial) (:fibers removed)))
    (is (not (:retired? (row first-cut :a))))
    (doseq [s [first-cut retired]]
      (is (nil? (c/step {} s [:insert :b d])))
      (is (nil? (c/step {} s [:insert :a empty-decl]))))
    (is (some? (c/step {} first-cut [:insert :b (c/component #{} #{:two/x} :done)])))
    (is (nil? (c/step {} first-cut [:remove :a])))
    (is (:retired? (row (c/step {} replacement [:retire :a]) :a)))
    (is (nil? (c/step {} retired [:remove :a 1])))
    (doseq [cmd [[:retire :a 1] [:retire :a 5] [:retire :a nil] [:remove :a 1] [:retire :missing]]]
      (is (nil? (c/step {} replacement cmd))))
    (is (nil? (c/step {} c/initial [:insert :a {:entry :done :provides [] :requires #{}}])))
    (is (nil? (c/step {} c/initial [:insert :a (assoc d :priority 1)])))
    (is (nil? (c/step {} first-cut [:unknown :a])))
    (is (= 9223372036854775808N (:time (c/step {} (assoc c/initial :time Long/MAX_VALUE) [:insert :a d])))))
  (doseq [command [nil :insert [] [:insert] ["insert" :a] [:begin 3 {}] [:begin :a {} :extra]]]
    (is (nil? (c/step {} c/initial command)))))

(deftest target-and-scope
  (doseq [value [nil false 0]]
    (let [d (c/component #{} #{:k :reserved} :make)
          user (c/component #{:k} #{} :read)
          prog {:make {:action [:provide :k value]}
                :read {:action [:operate :k (fn [x] [x identity x])]
                       :next (fn [out] (when (= out [:value value]) :done))}
                :done {:action [:unit]}}
          pair (advance prog c/initial [:insert :p d] [:insert :u user])
          starting (advance prog pair [:begin :p {}])
          ready (advance prog starting [:finish :p])
          joined (advance prog ready [:begin :u {:k :p}] [:iter :u] [:finish :u])
          other (advance prog ready [:insert :v (c/component #{:reserved} #{} :done)])
          leaving (advance prog joined [:retire :p] [:leave :p])]
      (is (nil? (c/step prog leaving [:unload :p])))
      (is (contains? (table ready :p) :k))
      (is (= value (get (table ready :p) :k)))
      (is (= :active (:phase (row joined :u))))
      (doseq [s [pair starting leaving]]
        (is (nil? (c/step prog s [:begin :u {:k :p}]))))
      (doseq [view [{} {:k :missing} {:k nil} {"k" :p} nil]]
        (is (nil? (c/step prog ready [:begin :u view]))))
      (is (nil? (c/step prog other [:begin :v {:reserved :p}])))
      (is (some? (c/step prog (c/step prog ready [:retire :p]) [:begin :u {:k :p}])))
      (testing "An extra routing entry cannot grant access to an undeclared key"
        (let [thief (advance prog ready [:insert :t (c/component #{} #{} :read)] [:begin :t {:k :p}])]
          (is (nil? (c/step prog thief [:iter :t])))
          (is (nil? (c/step prog thief [:finish :t]))))))))

(deftest exact-stage-shapes-and-failed-landings
  (let [base (advance {} c/initial [:insert :p (c/component #{} #{:k} :run)] [:begin :p {}])
        land (fn [action] (c/step {:run {:action action}} base [:finish :p]))]
    (doseq [bad [nil [] '(:unit) [:unknown] [:unit :ignored] [:provide :k] [:provide "k" 0]
                 [:provide :unreserved 1] [:operate :k nil] [:instantiate] [:instantiate {}]]]
      (is (nil? (land bad))))
    (is (nil? (c/step {:run {:action [:instantiate (assoc empty-decl :priority 1)]}} base [:finish :p :child])))
    (is (nil? (c/step {:run {:action [:unit]}} base [:finish :p 12])))
    (is (some? (c/step {:run {:action [:unit]}} base [:finish :p nil])))
    (is (nil? (c/step {} base [:finish :p])))
    (is (nil? (c/step unit-code base [:unload :p])))
    (let [prog {:run {:action [:provide :k 6] :next :act}}
          next-cut (advance prog base [:iter :p])]
      (is (nil? (c/step prog base [:finish :p])))
      (is (nil? (c/step (assoc prog :act {:action [:provide :k 9]}) next-cut [:finish :p])))
      (is (nil? (c/step (assoc prog :act {:action [:operate :k (constantly nil)]}) next-cut [:finish :p])))
      (doseq [bad-reply [false 6 [7 :oops nil] [7 identity]]]
        (is (nil? (c/step (assoc prog :act {:action [:operate :k (constantly bad-reply)]}) next-cut [:finish :p]))))
      (is (nil? (c/step (assoc prog :act {:action [:unit] :next (constantly 13)}) next-cut [:finish :p])))
      (is (= {:k 6} (table next-cut :p)))
      (is (nil? (c/step prog next-cut [:divert :p])))
      (is (nil? (c/step prog next-cut [:divert-land :p]))))))

(deftest inverses-apply-to-current-values-in-reverse-order
  (let [plus (fn [n] (fn [v] [(+ v n) #(- % n) v]))
        prog {:seed {:action [:provide :n 3]}
              :add {:action [:operate :n (plus 7)] :next :twice}
              :twice {:action [:operate :n (fn [v] [(* v 2) #(/ % 2) v])]}
              :plus-seven {:action [:operate :n (plus 7)]}
              :plus-five {:action [:operate :n (plus 5)]}}
        provider (advance prog c/initial [:insert :p (c/component #{} #{:n} :seed)] [:begin :p {}] [:finish :p])
        run-user (fn [s actor label cmds]
                   (apply advance prog s [:insert actor (c/component #{:n} #{} label)] [:begin actor {:n :p}] cmds))
        undo-user (fn [s actor] (advance prog s [:retire actor] [:leave actor] [:unload actor]))
        twice (run-user provider :u :add [[:iter :u] [:finish :u]])
        one (run-user provider :a :plus-seven [[:finish :a]])
        two (run-user one :b :plus-five [[:finish :b]])]
    (is (= {:n 20} (table twice :p)))
    (is (= {:n 3} (table (undo-user twice :u) :p)))
    (is (= [7 6] (map first (:stack (row twice :u)))))
    (is (= {:n 15} (table two :p)))
    (is (= {:n 8} (table (undo-user two :a) :p)))
    (is (= {:n 3} (table (undo-user (undo-user two :a) :b) :p)))
    (is (= {:n 3} (table provider :p)))))

(deftest divert-and-relied
  (let [prog {:give {:action [:provide :k 2]}
              :act {:action [:operate :k (fn [x] [(inc x) dec x])]}}
        live (advance prog c/initial [:insert :p (c/component #{} #{:k} :give)] [:begin :p {}] [:finish :p]
                      [:insert :c (c/component #{:k} #{} :act)] [:begin :c {:k :p}])
        stale (advance prog live [:retire :p] [:leave :p])
        canceled (advance prog stale [:divert :c])
        landed (advance prog stale [:divert-land :c])]
    (is (nil? (c/step prog live [:leave :p])))
    (is (nil? (c/step prog stale [:finish :c])))
    (is (nil? (c/step prog stale [:iter :c])))
    (is (nil? (c/step prog stale [:remove :p])))
    (is (= {:k 2} (table canceled :p)))
    (is (= {:k 3} (table landed :p)))
    (is (empty? (:stack (row canceled :c))))
    (is (= 1 (count (:stack (row landed :c)))))
    (doseq [s [stale canceled landed]]
      (is (nil? (c/step prog s [:unload :p]))))
    (doseq [s [canceled landed]]
      (let [freed (advance prog s [:unload :c])
            clean (advance prog freed [:unload :p] [:remove :p])]
        (is (= {:k 2} (table freed :p)))
        (is (= :inactive (:phase (row freed :c))))
        (is (nil? (row clean :p)))))))

(deftest allocation-draw-and-name-reuse
  (let [child (c/component #{} #{:exclusive} :done)
        prog {:make {:action [:instantiate child] :next (fn [out] (when (= out [:child :child]) :done))}
              :done {:action [:unit] :next (fn [out] (when-not (= out [:unit]) :wrong))}}
        before (advance prog c/initial [:insert :parent (c/component #{} #{} :make)] [:begin :parent {}])
        middle (advance prog before [:iter :parent :child])
        active (advance prog middle [:finish :parent])
        clear-parent (fn [s] (advance prog s [:retire :parent] [:leave :parent] [:unload :parent]))
        ordinary (clear-parent active)
        withdrawn (advance prog active [:retire :child] [:remove :child])
        reused (advance prog withdrawn [:insert :child child])
        cleaned (clear-parent reused)]
    (is (nil? (c/step prog before [:iter :parent])))
    (is (nil? (c/step prog before [:iter :parent :parent])))
    (is (nil? (c/step prog before [:finish :parent :child])))
    (is (nil? (c/step prog (advance prog before [:insert :other child]) [:iter :parent :child])))
    (is (= 3 (:birth (row active :child))))
    (is (= :parent (:parent (row active :child))))
    (is (true? (:retired? (row ordinary :child))))
    (is (nil? (c/step prog ordinary [:remove :parent])))
    (is (empty? (:fibers (advance prog ordinary [:remove :child] [:remove :parent]))))
    (is (= (row reused :child) (row cleaned :child)))
    (is (false? (:retired? (row cleaned :child))))
    (is (= (row reused :child) (row (advance prog cleaned [:remove :parent]) :child)))))

(deftest unused-routes-do-not-prevent-unload
  (let [prog {:make {:action [:provide :k false]} :done {:action [:unit]}}
        provider (advance prog c/initial [:insert :p (c/component #{} #{:k} :make)] [:begin :p {}] [:finish :p])
        foreign (advance prog provider [:insert :reader empty-decl] [:begin :reader {:k :p}] [:finish :reader])
        released (advance prog foreign [:retire :p] [:leave :p] [:unload :p])]
    (is (= :inactive (:phase (row released :p))))
    (is (= {} (table released :p)))
    (is (= (row foreign :reader) (row released :reader)))))

(deftest own-provision-supports-an-operation-before-activation
  (let [prog {:start {:action [:provide :k nil] :next :edit}
              :edit {:action [:operate :k (fn [v] (when (nil? v) [false (constantly nil) :edited]))]}}
        begun (advance prog c/initial [:insert :p (c/component #{} #{:k} :start)] [:begin :p {}])
        active (advance prog begun [:iter :p] [:finish :p])
        freed (advance prog active [:retire :p] [:leave :p] [:unload :p])]
    (is (= {:k false} (table active :p)))
    (is (= {} (table freed :p)))
    (is (nil? (:view (row freed :p))))
    (is (empty? (:stack (row freed :p))))))

(deftest secondary-indexes-stay-canonical
  (let [prog {:p-init {:action [:provide :k1 1] :next :p-init2}
              :p-init2 {:action [:provide :k2 2]}
              :c-init {:action [:unit]}
              :mk-child {:action [:instantiate (c/component #{} #{:ck} :done)]}
              :done {:action [:unit]}}
        s1 (advance prog c/initial
                    [:insert :p (c/component #{} #{:k1 :k2} :p-init)]
                    [:begin :p {}] [:iter :p] [:finish :p]
                    ;; Consumer routes TWO distinct keys to the SAME provider :p
                    [:insert :c (c/component #{:k1 :k2} #{} :c-init)]
                    [:begin :c {:k1 :p :k2 :p}] [:finish :c]
                    [:insert :par (c/component #{} #{} :mk-child)]
                    [:begin :par {}] [:finish :par :ch])]
    (is (= #{:k1 :k2 :ck} (:provided s1)))
    (is (= {:p #{:c}} (:relied-by s1)))
    (is (= {:par #{:ch}} (:children s1)))
    (let [s2 (advance prog s1
                      [:retire :c] [:leave :c] [:unload :c] [:remove :c]
                      [:retire :p] [:leave :p] [:unload :p] [:remove :p]
                      [:retire :par] [:leave :par] [:unload :par]
                      [:remove :ch] [:remove :par])]
      (is (= {} (:fibers s2)))
      (is (= #{} (:provided s2)))
      (is (= {} (:relied-by s2)))
      (is (= {} (:children s2))))))

(defn -main [& _]
  (let [{:keys [fail error]} (run-tests 'cordis.core-test)]
    (when (pos? (+ fail error)) (System/exit 1))))
