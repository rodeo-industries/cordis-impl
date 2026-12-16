(ns cordis-test
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing run-tests]]
            [cordis :as cordis]
            [cordis.core :as core]
            [cordis.main :as main]
            [cordis.windows-acl :as win-acl]
            [cordis.workspace :as workspace]
            [cordis-file-test]
            [cordis-resources-test])
  (:import [java.nio.file Files]
           [java.util.concurrent CountDownLatch TimeUnit]))

(deftest entrypoints-and-attachments
  (let [{:keys [register-entrypoint entrypoint-value attach! detach! inspect-entrypoint list-entrypoints]}
        (cordis/application)
        other (cordis/application)
        larger {:target :ui/font-size :transform #(+ % 2)}]
    (register-entrypoint :ui/font-size 14 {:accepts? pos-int?})
    (let [reading (attach! larger)
          slides (attach! larger)]
      (is (= 18 (entrypoint-value :ui/font-size)))
      (is (= [reading slides] (:attachments (inspect-entrypoint :ui/font-size))))
      (is (thrown? Exception ((:detach! other) reading)))
      (detach! reading)
      (is (= 16 (entrypoint-value :ui/font-size)))
      (is (thrown? Exception (detach! reading)))
      (let [twice (attach! {:target :ui/font-size :transform #(* 2 %)})]
        (is (= 32 (entrypoint-value :ui/font-size)))
        (detach! slides)
        (is (= 28 (entrypoint-value :ui/font-size)))
        (detach! twice)
        (is (= 14 (entrypoint-value :ui/font-size)))))
    (register-entrypoint :search/find identity)
    (attach! {:target :search/find :transform (fn [previous] #(previous (.trim ^String %)))})
    (is (= "cordis" ((entrypoint-value :search/find) " cordis ")))
    (register-entrypoint :x/nil nil)
    (register-entrypoint :x/false false)
    (is (nil? (entrypoint-value :x/nil)))
    (is (false? (entrypoint-value :x/false)))
    (is (= [:search/find :ui/font-size :x/false :x/nil] (list-entrypoints)))
    (is (thrown? Exception (register-entrypoint :x/nil :changed)))
    (is (thrown? Exception (register-entrypoint "wrong" 1)))
    (is (thrown? Exception (entrypoint-value :absent)))
    (is (thrown? Exception (attach! {:target :absent :transform identity})))
    (is (= [] ((:list-entrypoints other))))))

(deftest constraints-and-atomic-replay
  (let [{:keys [register-entrypoint entrypoint-value inspect-entrypoint attach! detach!]} (cordis/application)]
    (is (thrown? Exception (register-entrypoint :k -1 {:accepts? pos-int?})))
    (register-entrypoint :locked 1 {:unmodifiable true})
    (is (thrown? Exception (attach! {:target :locked :transform inc})))
    (register-entrypoint :fixed 1)
    (is (thrown? Exception (attach! {:target :fixed :transform identity :replace-accepts? nil})))
    (register-entrypoint :k 1 {:accepts? pos-int? :allow-constraint-rewrite true})
    (let [as-string (attach! {:target :k :transform str :replace-accepts? string?})
          clear (attach! {:target :k :transform (constantly false) :replace-accepts? nil})]
      (is (false? (entrypoint-value :k)))
      (detach! clear)
      (is (identical? string? (get-in (inspect-entrypoint :k) [:effective-options :accepts?])))
      (is (= "1" (entrypoint-value :k)))
      (detach! as-string)
      (is (identical? pos-int? (get-in (inspect-entrypoint :k) [:effective-options :accepts?]))))
    (let [inc-handle (attach! {:target :k :transform inc})
          dec-handle (attach! {:target :k :transform dec})
          final (attach! {:target :k :transform (constantly 42)})
          before (inspect-entrypoint :k)]
      ;; Without inc, dec would produce zero. The final transform cannot hide it.
      (is (thrown? Exception (detach! inc-handle)))
      (is (thrown? Exception (attach! {:target :k :transform (fn [_] (throw (ex-info "stop" {})))})))
      (is (= before (inspect-entrypoint :k)))
      (is (= 42 (entrypoint-value :k)))
      (doseq [handle [final dec-handle inc-handle]] (detach! handle))
      (is (= 1 (entrypoint-value :k))))))

(deftest owned-registration-and-cascade
  (let [{:keys [register-entrypoint entrypoint-value list-entrypoints inspect-entrypoint attach! detach!]}
        (cordis/application)
        escaped (atom nil)
        installs (atom 0)]
    (register-entrypoint :root 0)
    (let [preceding (attach! {:target :root :transform inc})
          owner (attach! {:target :root :transform inc
                          :install (fn [register]
                                     (swap! installs inc)
                                     (reset! escaped register)
                                     (register :rank 1 {:accepts? pos-int?}))})
          child (attach! {:target :rank :transform inc :install #(% :nested nil)})
          leaf (attach! {:target :nested :transform (constantly :live)})]
      (is (= owner (:owner (inspect-entrypoint :rank))))
      (is (= child (:owner (inspect-entrypoint :nested))))
      (is (thrown? Exception (@escaped :late 1)))
      (detach! preceding)
      (is (= 1 @installs))
      (is (thrown? Exception (detach! owner)))
      (is (= :live (entrypoint-value :nested)))
      (is (= 2 (entrypoint-value :rank)))
      (is (= 1 (entrypoint-value :root)))
      (detach! owner {:cascade? true})
      (is (= [:root] (list-entrypoints)))
      (is (= 0 (entrypoint-value :root)))
      (is (thrown? Exception (detach! leaf)))
      (is (thrown? Exception (detach! child))))
    (doseq [install [(fn [reg] (reg :new false) (reg :root 4))
                     (fn [reg] (reg :new nil) (throw (ex-info "failed install" {})))
                     (fn [_] (register-entrypoint :reentrant nil))]]
      (is (thrown? Exception (attach! {:target :root :transform inc :install install})))
      (is (= [:root] (list-entrypoints)))
      (is (empty? (:attachments (inspect-entrypoint :root))))
      (is (= 0 (entrypoint-value :root))))))

(deftest atomic-publication-and-serialized-writers
  (let [{:keys [register-entrypoint entrypoint-value list-entrypoints attach!]} (cordis/application)
        entered (promise) release (promise) second-started (promise)
        calls (atom [])]
    (register-entrypoint :root 0)
    (let [first-edit (future
                       (attach! {:target :root :transform inc
                                 :install (fn [reg]
                                            (swap! calls conj :first)
                                            (reg :first 1)
                                            (deliver entered true)
                                            (when (= :timeout (deref release 5000 :timeout))
                                              (throw (ex-info "Timed out waiting for release" {}))))}))]
      (try
        (is (= true (deref entered 5000 :timeout)))
        (let [second-edit (future (deliver second-started true)
                                  (attach! {:target :root :transform inc
                                            :install (fn [reg] (swap! calls conj :second) (reg :second 2))}))]
          (is (= true (deref second-started 5000 :timeout)))
          (is (= [:root] (list-entrypoints)))
          (is (= 0 (entrypoint-value :root)))
          (deliver release true)
          (is (not= :timeout (deref first-edit 5000 :timeout)))
          (is (not= :timeout (deref second-edit 5000 :timeout)))
          (is (= [:first :second] @calls))
          (is (= [:first :root :second] (list-entrypoints)))
          (is (= 2 (entrypoint-value :root))))
        (finally (deliver release true))))))

(deftest installation-scope-expires-across-threads
  (let [{:keys [register-entrypoint entrypoint-value attach!]} (cordis/application)
        later (promise)
        work (promise)]
    (register-entrypoint :root 0)
    (try
      (attach! {:target :root :transform inc
                :install (fn [register-owned]
                           (doseq [register [register-owned register-entrypoint]]
                             (let [rejected (future
                                              (try (register :wrong-thread 1) false
                                                   (catch clojure.lang.ExceptionInfo _ true)))]
                               (is (= true (deref rejected 5000 :timeout)))))
                           (deliver work (future
                                           (when (= true (deref later 5000 :timeout))
                                             (register-entrypoint :later false)))))})
      (deliver later true)
      (is (= :later (deref @work 5000 :timeout)))
      (is (false? (entrypoint-value :later)))
      (is (thrown? Exception (entrypoint-value :wrong-thread)))
      (finally (deliver later true)))))

(deftest registrar-recovers-after-a-rejected-declaration
  (let [{:keys [register-entrypoint attach! list-entrypoints entrypoint-value]} (cordis/application)]
    (register-entrypoint :root 0)
    (attach! {:target :root :transform inc
              :install (fn [register]
                         (is (thrown-with-msg? clojure.lang.ExceptionInfo #"installation scope"
                               (register :child 1 {:accepts? (fn [_] (register :nested 2))})))
                         (is (= :child (register :child false)))
                         (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Duplicate entrypoint"
                               (register :child true))))})
    (is (= [:child :root] (list-entrypoints)))
    (is (false? (entrypoint-value :child)))))

(deftest kernel-controls-publication
  (let [{:keys [register-entrypoint entrypoint-value inspect-entrypoint attach! inspect-kernel]} (cordis/application)
        step core/step
        commands (atom [])
        labels (atom [])]
    (with-redefs [core/step (fn [p cut [rule _ declaration :as cmd]]
                              (swap! commands conj rule)
                              (when (= rule :insert) (swap! labels conj (:entry declaration)))
                              (step p cut cmd))]
      (register-entrypoint :root 1)
      (attach! {:target :root :transform inc}))
    ;; The root entrypoint and attachment each run as a real cordis.core fiber:
    ;; the attachment declares :requires #{:root} and mutates :root via :operate.
    (is (= [:insert :begin :finish :insert :begin :finish] @commands))
    (is (= 2 (count (set @labels))))
    (is (= 2 (count (:fibers (inspect-kernel)))))
    (let [before (inspect-entrypoint :root)]
      (with-redefs [core/step (fn [p cut cmd] (when-not (= :finish (first cmd)) (step p cut cmd)))]
        (is (thrown? Exception (attach! {:target :root :transform inc}))))
      (is (= before (inspect-entrypoint :root)))
      (is (= 2 (entrypoint-value :root))))))

(deftest declarative-dependencies-and-order-independent-quiescence
  (let [db {:provides {:db/url "sqlite://local" :db/read (constantly :ok)}
            :options {:db/url {:accepts? string?} :db/read {:accepts? ifn?}}}
        hub {:provides {:app/extensions (sorted-map) :app/items []}
             :options {:app/extensions {:accepts? map?} :app/items {:accepts? vector?}}}
        ext-a {:requires #{:app/extensions :db/read}
               :extends {:app/extensions {:assoc [:alpha {:db true}]}}}
        ext-b {:requires #{:app/extensions :db/url}
               :extends {:app/extensions {:assoc [:beta {:url true}]}
                         :app/items {:conj :item-b}}
               :provides {:beta/ready true}}
        ext-c {:requires #{:beta/ready :app/extensions}
               :extends {:app/extensions {:assoc [:gamma {:needs :beta}]}}}
        run-order (fn [plugins]
                    (let [{:keys [attach! list-entrypoints entrypoint-value list-fibers inspect-kernel]}
                          (cordis/application)]
                      (doseq [p plugins] (attach! p))
                      {:entrypoints (list-entrypoints)
                       :extensions (entrypoint-value :app/extensions)
                       :items (entrypoint-value :app/items)
                       :beta (entrypoint-value :beta/ready)
                       :phases (set (map :phase (list-fibers)))
                       :missing (into #{} (mapcat :missing) (list-fibers))
                       :fiber-count (count (:fibers (inspect-kernel)))}))]
    ;; Load consumers before providers: fibers stay dormant :inactive until satisfied.
    (let [{:keys [attach! entrypoint-value list-fibers]} (cordis/application)]
      (attach! ext-c)
      (attach! ext-b)
      (attach! ext-a)
      (is (= #{:inactive} (set (map :phase (list-fibers)))))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"not active" (entrypoint-value :beta/ready)))
      ;; Duplicate provision against a dormant fiber is rejected by cordis.core insertable?.
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Duplicate entrypoint"
                            (attach! {:provides {:beta/ready false}})))
      ;; Self-dependency is rejected at validation time.
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"cannot require"
                            (attach! {:requires #{:self/k} :provides {:self/k 1}})))
      (attach! hub)
      ;; Still waiting on :db/*
      (is (= {} (entrypoint-value :app/extensions)))
      (attach! db)
      ;; All fibers activate automatically to quiescence.
      (is (= #{:active} (set (map :phase (list-fibers)))))
      (is (= {:alpha {:db true} :beta {:url true} :gamma {:needs :beta}}
             (entrypoint-value :app/extensions)))
      (is (= [:item-b] (entrypoint-value :app/items))))
    ;; Order-independent confluence across forward, reverse, and interleaved orders.
    (let [forward (run-order [db hub ext-a ext-b ext-c])
          reverse-order (run-order [ext-c ext-b ext-a hub db])
          interleaved (run-order [ext-b hub ext-c db ext-a])]
      (is (= #{:active} (:phases forward)))
      (is (empty? (:missing forward)))
      (is (= 5 (:fiber-count forward)))
      (is (= forward reverse-order))
      (is (= forward interleaved)))))

(deftest provider-detach-cascades-unload-and-reactivates
  (let [{:keys [attach! detach! entrypoint-value list-fibers inspect-kernel]} (cordis/application)
        unloads (atom [])
        step core/step]
    (attach! {:provides {:app/ext (sorted-map)} :options {:app/ext {:accepts? map?}}})
    (let [p-handle (attach! {:provides {:db/conn :v1}})
          _c-handle (attach! {:requires #{:db/conn :app/ext}
                              :extends {:app/ext {:assoc [:c :from-c]}}
                              :provides {:c/api :ready}})
          _d-handle (attach! {:requires #{:c/api :app/ext}
                              :extends {:app/ext {:assoc [:d :from-d]}}})]
      (is (= {:c :from-c :d :from-d} (entrypoint-value :app/ext)))
      (is (= :ready (entrypoint-value :c/api)))
      ;; Observe real cordis.core unload order when detaching P:
      ;; D must unload before C, and C must unload before P (enforced by Relied).
      (with-redefs [core/step (fn [program cut [rule actor :as cmd]]
                                (when (= :unload rule)
                                  (swap! unloads conj (get-in cut [:fibers actor :component :provides])))
                                (step program cut cmd))]
        (detach! p-handle))
      (is (= [#{} #{:c/api} #{:db/conn}] @unloads))
      ;; Inverses cleanly removed :c and :d; C and D remain resident and :inactive.
      (is (= {} (entrypoint-value :app/ext)))
      (is (= 2 (count (filter #(= :inactive (:phase %)) (list-fibers)))))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"not active" (entrypoint-value :c/api)))
      ;; Registering a replacement provider automatically reactivates C and D.
      (attach! {:provides {:db/conn :v2}})
      (is (= #{:active} (set (map :phase (list-fibers)))))
      (is (= :v2 (entrypoint-value :db/conn)))
      (is (= :ready (entrypoint-value :c/api)))
      (is (= {:c :from-c :d :from-d} (entrypoint-value :app/ext)))
      (is (= 4 (count (:fibers (inspect-kernel))))))))

(deftest review-regressions-defaults-reservations-cascade-placement-and-gc
  ;; Finding 1: :merge-defaults must preserve existing values at every nesting depth (including nil/false).
  (let [{:keys [register-entrypoint attach! entrypoint-value]} (cordis/application)]
    (register-entrypoint :settings/defaults {} {:accepts? map?})
    (attach! {:requires #{:settings/defaults}
              :extends {:settings/defaults
                        {:merge-defaults {:threads/path "/custom/history.db"
                                          :flag false
                                          :nullable nil
                                          :nested {:keep "existing" :flag false}}}}})
    (attach! {:requires #{:settings/defaults}
              :extends {:settings/defaults
                        {:merge-defaults {:threads/path "/global/history.db"
                                          :flag true
                                          :nullable "fallback"
                                          :added "default"
                                          :nested {:keep "default" :flag true :extra 42}}}}})
    (is (= {:threads/path "/custom/history.db"
            :flag false
            :nullable nil
            :added "default"
            :nested {:keep "existing" :flag false :extra 42}}
           (entrypoint-value :settings/defaults))))

  ;; Finding 3: installer-owned names are reserved even while their plugin fiber is inactive.
  (let [{:keys [attach! register-entrypoint entrypoint-value]} (cordis/application)]
    (attach! {:requires #{:db}
              :install (fn [reg] (reg :index 1))})
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Duplicate entrypoint"
                          (register-entrypoint :index 2)))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Duplicate entrypoint"
                          (attach! {:provides {:index 2}})))
    (register-entrypoint :db :ready)
    (is (= 1 (entrypoint-value :index))))

  ;; Finding 4: cascading detach retires inactive attachments/extensions targeting owned entrypoints.
  (let [{:keys [attach! detach! register-entrypoint entrypoint-value list-fibers]} (cordis/application)]
    (let [dep-h (attach! {:provides {:dep/x 1}})
          owner-h (attach! {:provides {:hub/ext (sorted-map)} :options {:hub/ext {:accepts? map?}}})
          ext-h (attach! {:requires #{:hub/ext :dep/x}
                          :extends {:hub/ext {:assoc [:k :v]}}})]
      (is (= {:k :v} (entrypoint-value :hub/ext)))
      ;; Suspend ext-h by detaching :dep/x, then cascade-detach owner-h.
      (detach! dep-h)
      (is (= {} (entrypoint-value :hub/ext)))
      (detach! owner-h {:cascade? true})
      (is (thrown? Exception (detach! ext-h)))
      ;; When :dep/x and a new :hub/ext return, the retired extension must not resurrect.
      (attach! {:provides {:dep/x 2}})
      (register-entrypoint :hub/ext (sorted-map) {:accepts? map?})
      (is (= {} (entrypoint-value :hub/ext)))
      (is (= 2 (count (list-fibers))))))

  ;; Finding 6: explicit override colliding with :extends is rejected on attach.
  (let [{:keys [register-entrypoint attach!]} (cordis/application)]
    (register-entrypoint :a 1)
    (register-entrypoint :b (sorted-map))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Duplicate extension"
                          (attach! {:target :a :transform inc :extends {:b {:assoc [:x 1]}}} :b))))

  ;; Finding 9: unreachable compiled stages are reclaimed after detach.
  (let [snapshot-atom (atom nil)
        orig-quiesce @#'cordis.registry/quiesce]
    (let [{:keys [register-entrypoint attach! detach! entrypoint-value]} (cordis/application)]
      (with-redefs [cordis.registry/quiesce (fn [st]
                                              (let [res (orig-quiesce st)]
                                                (reset! snapshot-atom res)
                                                res))]
        (register-entrypoint :root 0)
        (dotimes [_ 100]
          (let [h (attach! {:target :root :transform inc})]
            (detach! h)))
        (is (= 0 (entrypoint-value :root)))
        (is (= 1 (count (:program @snapshot-atom))))
        (is (empty? (:op-specs @snapshot-atom)))
        (is (empty? (:draws @snapshot-atom)))))))

(deftest follow-up-review-structural-order-self-child-cycles-and-distinct-attachments
  ;; Follow-up Finding 4: parent always precedes children regardless of target name,
  ;; and sibling children sort by numeric index (2 before 10).
  (doseq [target [:a :registry]]
    (let [{:keys [register-entrypoint attach! entrypoint-value]} (cordis/application)]
      (register-entrypoint target {})
      (attach! {:provides {:parent-ready true}
                :extends {target {:transform #(assoc % :count 0)}}
                :children [{:requires #{:parent-ready}
                            :extends {target {:transform #(update % :count inc)}}}]})
      (is (= {:count 1} (entrypoint-value target)))))
  (let [{:keys [register-entrypoint attach! entrypoint-value inspect-entrypoint detach!]} (cordis/application)]
    (register-entrypoint :seq [])
    (let [h (attach! {:children (mapv (fn [i] {:extends {:seq {:conj i}}}) (range 12))})]
      (is (= (vec (range 12)) (entrypoint-value :seq)))
      ;; Follow-up Finding 7: inspect-entrypoint returns each handle once in attachment order.
      (is (= [h] (:attachments (inspect-entrypoint :seq))))
      (run! detach! (:attachments (inspect-entrypoint :seq)))
      (is (= [] (entrypoint-value :seq)))))

  ;; Follow-up Finding 6 & Second follow-up Finding 5: reject parent requirements reserved by
  ;; its own :children or :install, reporting :install cycles inside the registrar so fallback works.
  (let [{:keys [attach! register-entrypoint entrypoint-value]} (cordis/application)]
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"cannot require"
                          (attach! {:requires #{:gate}
                                    :children [{:provides {:gate 1}}]})))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"cannot require"
                          (attach! {:requires #{:gate}
                                    :install (fn [reg] (reg :gate 1))})))
    (let [recovered (atom false)]
      (attach! {:requires #{:gate}
                :install (fn [reg]
                           (try
                             (reg :gate 1)
                             (catch clojure.lang.ExceptionInfo _
                               (reset! recovered true)
                               (reg :index 42))))})
      (is (true? @recovered))
      (register-entrypoint :gate true)
      (is (= 42 (entrypoint-value :index))))))

(deftest third-follow-up-callable-identity-linear-scaling-placement-probes-cycles-and-inactive-inspect
  ;; Finding 6: tail append passes the exact published callable (identical?) and scales O(n).
  (let [{:keys [register-entrypoint attach! entrypoint-value]} (cordis/application)
        calls (atom 0)
        events (atom [])]
    (register-entrypoint :handler (fn [x] x))
    (attach! {:target :handler :transform (fn [prev] (fn [x] (prev x)))})
    (let [published (entrypoint-value :handler)]
      (attach! {:target :handler
                :transform (fn [prev]
                             (is (identical? published prev))
                             (fn [x] (prev x)))
                :install (fn [reg]
                           (swap! events conj :installed)
                           (reg :handler/meta true))})
      (is (= [:installed] @events)))
    (register-entrypoint :counter 0)
    (dotimes [_ 64]
      (attach! {:target :counter :transform (fn [x] (swap! calls inc) (inc x))}))
    (is (= 64 (entrypoint-value :counter)))
    (is (= 64 @calls)))

  ;; Finding 9b: mixed descriptor cycle check runs after explicit target placement.
  (let [{:keys [register-entrypoint attach! entrypoint-value]} (cordis/application)]
    (register-entrypoint :actual 0)
    (attach! {:target :template :transform inc :provides {:template 3}} :actual)
    (is (= [1 3] (mapv entrypoint-value [:actual :template]))))

  ;; Finding 11: known transform failures reject BEFORE initial :install runs (including :requires, :extends, :children).
  (doseq [plugin [{:requires #{} :target :n :transform dec
                   :install (fn [r] (throw (AssertionError. "installer should not run")))}
                  {:extends {:n {:transform dec}}
                   :install (fn [r] (throw (AssertionError. "installer should not run")))}
                  {:children [{:extends {:n {:transform dec}}}]
                   :install (fn [r] (throw (AssertionError. "installer should not run")))}]]
    (let [{:keys [register-entrypoint attach! entrypoint-value]} (cordis/application)]
      (register-entrypoint :n 1 {:accepts? pos-int?})
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"predicate" (attach! plugin)))
      (is (= 1 (entrypoint-value :n)))))

  ;; Finding 12 (initial attach): first-time registration reports dormant-consumer failure inside registrar.
  (let [{:keys [attach! entrypoint-value]} (cordis/application)
        retried (atom false)]
    (attach! {:extends {:size {:transform dec}}})
    (attach! {:install (fn [reg]
                         (try
                           (reg :size 1 {:accepts? pos-int?})
                           (catch clojure.lang.ExceptionInfo _
                             (reset! retried true)
                             (reg :size 2 {:accepts? pos-int?}))))})
    (is (true? @retried))
    (is (= 1 (entrypoint-value :size))))

  ;; Finding 13: reject closed dependency cycles among a descriptor's own children.
  (let [{:keys [attach!]} (cordis/application)]
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Cyclic dependency"
                          (attach! {:children [{:requires #{:right} :provides {:left 1}}
                                               {:requires #{:left} :provides {:right 2}}]}))))

  ;; Finding 14: inspect-entrypoint distinguishes an inactive reservation from an unknown name.
  (let [{:keys [attach! inspect-entrypoint]} (cordis/application)]
    (attach! {:requires #{:database} :children [{:provides {:index 1}}]})
    (let [ex (try (inspect-entrypoint :index) nil (catch clojure.lang.ExceptionInfo e e))]
      (is (some? ex))
      (is (= :inactive (:reason (ex-data ex)))))))

(deftest fourth-follow-up-in-registrar-validation-inactive-legacy-and-duplicate-precedence
  ;; Finding 3 (attach, Repro A): reg :gate waking a dormant consumer that breaks :n throws inside registrar.
  (let [{:keys [register-entrypoint attach! entrypoint-value]} (cordis/application)
        fell-back (atom false)]
    (register-entrypoint :n 1 {:accepts? pos?})
    (attach! {:requires #{:gate} :extends {:n {:transform dec}}})
    (attach! {:install (fn [reg]
                         (try
                           (reg :gate true)
                           (catch clojure.lang.ExceptionInfo _
                             (reset! fell-back true)
                             (reg :safe true))))})
    (is (true? @fell-back))
    (is (= 1 (entrypoint-value :n)))
    (is (= true (entrypoint-value :safe))))

  ;; Finding 3 (attach, Repro B): reg :gate un-deferring earlier :size so dormant dec breaks :size throws inside registrar.
  (let [{:keys [attach! entrypoint-value]} (cordis/application)
        fell-back (atom false)]
    (attach! {:requires #{:gate} :extends {:size {:transform dec}}})
    (attach! {:install (fn [reg]
                         (reg :size 1 {:accepts? pos?})
                         (try
                           (reg :gate true)
                           (catch clojure.lang.ExceptionInfo _
                             (reset! fell-back true)
                             (reg :safe true))))})
    (is (true? @fell-back))
    (is (= 1 (entrypoint-value :size)))
    (is (= true (entrypoint-value :safe))))

  ;; Finding 5: legacy attach! targeting a reserved inactive entrypoint reports :inactive consistently.
  (let [{:keys [attach!]} (cordis/application)]
    (attach! {:requires #{:missing} :provides {:idx 1}})
    (let [ex (try (attach! {:target :idx :transform inc}) nil (catch clojure.lang.ExceptionInfo e e))]
      (is (some? ex))
      (is (= :inactive (:reason (ex-data ex))))
      (is (= :idx (:name (ex-data ex))))))

  ;; Finding 6: duplicate :provides across children reports Duplicate entrypoint before child cycle check.
  (let [{:keys [attach!]} (cordis/application)]
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Duplicate entrypoint"
                          (attach! {:children [{:provides {:a 1}}
                                               {:requires #{:b} :provides {:a 2}}
                                               {:requires #{:a} :provides {:b 3}}]})))))

(deftest final-polish-probe-dominance-registrar-lifetime-and-declarative-target
  ;; Codex #2a: dormant later layer does NOT suppress in-registrar error recovery;
  ;; reverse order (dormant earlier layer) DOES defer until installer registers :later.
  (let [{:keys [attach! entrypoint-value]} (cordis/application)
        retried (atom false)]
    (attach! {:extends {:size {:transform dec}}})
    (attach! {:requires #{:later} :extends {:size {:transform inc}}})
    (attach! {:install (fn [reg]
                         (try
                           (reg :size 1 {:accepts? pos-int?})
                           (catch clojure.lang.ExceptionInfo _
                             (reset! retried true)
                             (reg :size 2 {:accepts? pos-int?}))))})
    (is (true? @retried))
    (is (= 1 (entrypoint-value :size))))

  (let [{:keys [attach! entrypoint-value]} (cordis/application)
        retried (atom false)]
    (attach! {:requires #{:later} :extends {:size {:transform inc}}})
    (attach! {:extends {:size {:transform dec}}})
    (attach! {:install (fn [reg]
                         (try
                           (reg :size 1 {:accepts? pos-int?})
                           (catch clojure.lang.ExceptionInfo _
                             (reset! retried true)
                             (reg :size 2 {:accepts? pos-int?})))
                         (reg :later true))})
    (is (false? @retried))
    (is (= 1 (entrypoint-value :size))))

  ;; Codex #2b: earlier dormant layer whose providers form a closed cycle cannot activate
  ;; and does NOT suppress in-registrar error recovery.
  (let [{:keys [attach! entrypoint-value]} (cordis/application)
        retried (atom false)]
    (attach! {:requires #{:b} :provides {:a true}})
    (attach! {:requires #{:a :later} :provides {:b true} :extends {:size {:transform inc}}})
    (attach! {:extends {:size {:transform dec}}})
    (attach! {:install (fn [reg]
                         (try
                           (reg :size 1 {:accepts? pos-int?})
                           (catch clojure.lang.ExceptionInfo _
                             (reset! retried true)
                             (reg :size 2 {:accepts? pos-int?}))))})
    (is (true? @retried))
    (is (= 1 (entrypoint-value :size))))

  ;; Codex #3: expired registrar clears its scope holder in finally so it retains no prior snapshots.
  (let [{:keys [attach! entrypoint-value]} (cordis/application)]
    (attach! {:install (fn [reg] (reg :saved-reg reg))})
    (let [expired-reg (entrypoint-value :saved-reg)
          fields (.getDeclaredFields (.getClass ^Object expired-reg))]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"outside its installation scope"
                            (expired-reg :late 1)))
      (doseq [^java.lang.reflect.Field f fields
              :when (not (java.lang.reflect.Modifier/isStatic (.getModifiers f)))]
        (.setAccessible f true)
        (let [v (.get f expired-reg)]
          (when (instance? clojure.lang.Volatile v)
            (is (nil? @v)))))))

  ;; Codex #4 (unit): declarative primary :target remaps parent and child :extends on override.
  (let [{:keys [register-entrypoint attach! entrypoint-value]} (cordis/application)
        plugin {:target :ext
                :extends {:ext {:assoc [:parent 1]}}
                :children [{:requires #{:ready} :extends {:ext {:assoc [:child 2]}}}]}]
    (register-entrypoint :ext {})
    (register-entrypoint :alt {})
    (register-entrypoint :ready true)
    (attach! plugin :alt)
    (is (= {} (entrypoint-value :ext)))
    (is (= {:parent 1 :child 2} (entrypoint-value :alt)))
    ;; :target without :transform or matching :extends still throws Invalid plugin callback.
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Invalid plugin callback"
                          (attach! {:target :ext :provides {:other 1}}))))

  ;; Codex sign-off #3a & #3b: effective child cycle and self-dep checked AFTER placement override.
  (let [{:keys [register-entrypoint attach! entrypoint-value]} (cordis/application)]
    (register-entrypoint :alt {})
    ;; Pinning child extension to sibling's provided :right creates a cycle -> rejected.
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Cyclic dependency"
                          (attach! {:target :ext
                                    :children [{:provides {:left 1} :extends {:ext {:assoc [:a 1]}}}
                                               {:requires #{:left} :provides {:right {}}}]}
                                   :right)))
    ;; Pinning away a child's default-target self-dependency succeeds.
    (attach! {:target :self
              :children [{:provides {:self {}} :extends {:self {:assoc [:k 1]}}}]}
             :alt)
    (is (= {} (entrypoint-value :self)))
    (is (= {:k 1} (entrypoint-value :alt))))

  ;; Codex sign-off #5: mixed descriptor (parent :transform + child :extends on :target) remaps BOTH on override.
  (let [{:keys [register-entrypoint attach! entrypoint-value]} (cordis/application)]
    (register-entrypoint :default [])
    (register-entrypoint :alt [])
    (attach! {:target :default
              :transform #(conj % :parent)
              :children [{:extends {:default {:conj :child}}}]}
             :alt)
    (is (= [] (entrypoint-value :default)))
    (is (= [:parent :child] (entrypoint-value :alt)))))

(deftest round1-batch-detach-and-fatal-error-propagation
  ;; P1-2: registry/detach-handles detaches interdependent batch handles in one quiescence pass
  ;; regardless of input order or hash-map size, without self-blocking or double-removal.
  (let [reg-detach-handles (requiring-resolve 'cordis.registry/detach-handles)
        reg-attach (requiring-resolve 'cordis.registry/attach)
        reg-register (requiring-resolve 'cordis.registry/register)
        reg-initial @(requiring-resolve 'cordis.registry/initial)
        reg-list (requiring-resolve 'cordis.registry/list-entrypoints)
        reg-val (requiring-resolve 'cordis.registry/binding-value)
        h1 (Object.)
        h2 (Object.)
        p {:target :root :transform inc
           :install (fn [reg] (try (reg :child 10) (catch clojure.lang.ExceptionInfo _ nil)))}
        ;; Add >8 unrelated handles to push (:handles state) past PersistentArrayMap threshold
        s0 (reduce (fn [st i]
                     (let [k (keyword (str "pad-" i))]
                       (-> st
                           (reg-register nil k i {})
                           (reg-attach {:target k :transform inc} (Object.) {}))))
                   (reg-register reg-initial nil :root 0 {})
                   (range 10))
        s1 (-> s0
               (reg-attach p h1 {})
               (reg-attach p h2 {:override :child}))]
    (is (= 11 (reg-val s1 :child)))
    (doseq [order [[h1 h2] [h2 h1]]
            cascade? [false true]]
      (let [s2 (reg-detach-handles s1 order {:cascade? cascade?})]
        (is (= 0 (reg-val s2 :root)))
        (is (not (some #{:child} (reg-list s2))))
        (is (not (contains? (:handles s2) h1)))
        (is (not (contains? (:handles s2) h2)))))
    ;; External attachment still blocks :cascade? false and cascades cleanly with :cascade? true
    (let [ext (Object.)
          s-ext (reg-attach s1 {:target :child :transform #(* % 2)} ext {})]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Owned entrypoints have attachments"
                            (reg-detach-handles s-ext [h1 h2] {:cascade? false})))
      (let [s-casc (reg-detach-handles s-ext [h1 h2] {:cascade? true})]
        (is (not (contains? (:handles s-casc) ext)))
        (is (not (contains? (:handles s-casc) h1)))
        (is (not (contains? (:handles s-casc) h2))))))

  ;; P3-12: fatal JVM Error subclasses (not AssertionError/LinkageError) propagate directly
  ;; out of slot evaluation instead of being caught or deferred.
  (let [{:keys [register-entrypoint attach! detach! entrypoint-value]} (cordis/application)
        fatal-err (fn [] (proxy [Error] ["synthetic fatal jvm error"]))]
    (register-entrypoint :n 1)
    ;; Eager tail-append path (add-layer-to-slot)
    (is (thrown-with-msg? Error #"synthetic fatal jvm error"
                          (attach! {:target :n :transform (fn [_] (throw (fatal-err)))})))
    (is (= 1 (entrypoint-value :n)))
    ;; Delayed recompute path (recompute-slot-result triggered by removing an earlier layer)
    (let [flag (atom false)
          h1 (attach! {:target :n :transform inc})
          _h2 (attach! {:target :n :transform (fn [x] (if @flag (throw (fatal-err)) (+ x 10)))})]
      (is (= 12 (entrypoint-value :n)))
      (reset! flag true)
      (is (thrown-with-msg? Error #"synthetic fatal jvm error" (detach! h1)))
      (reset! flag false)
      (is (= 12 (entrypoint-value :n))))
    ;; Probe deferral path: a fatal Error must NOT be deferred by an installer!
    (let [installer-ran (atom false)]
      (register-entrypoint :m 1)
      (attach! {:requires #{:future-gate} :extends {:m {:transform inc}}})
      (is (thrown-with-msg? Error #"synthetic fatal jvm error"
                            (attach! {:target :m
                                      :transform (fn [_] (throw (fatal-err)))
                                      :install (fn [reg]
                                                 (reset! installer-ran true)
                                                 (reg :future-gate true))})))
      (is (false? @installer-ran))
      (is (= 1 (entrypoint-value :m))))
    ;; Recoverable AssertionError and LinkageError are still caught and rolled back cleanly.
    (is (thrown? AssertionError (attach! {:target :n :transform (fn [_] (throw (AssertionError. "assert")))})))
    (is (thrown? LinkageError (attach! {:target :n :transform (fn [_] (throw (LinkageError. "link")))})))
    (is (= 12 (entrypoint-value :n)))))

(deftest define-plugin-refer-and-prefix-list-eval
  (testing "define-plugin! supports require :refer and prefix lists"
    (let [app (cordis/application)]
      (try
        ((:define-plugin! app) "cordis/plugins/refer-pure"
         "(require '[clojure.string :refer [join]])
          {:provides {:r4/joined (join \"-\" [\"a\" \"b\" \"c\"])}}")
        (is (= "a-b-c" ((:entrypoint-value app) :r4/joined)))
        ((:define-plugin! app) "cordis/plugins/refer-prefix"
         "(require '[clojure [string :refer [upper-case]] [set :as cset]])
          {:provides {:r4/up (upper-case \"ok\")
                      :r4/u (cset/union #{1} #{2})}}")
        (is (= "OK" ((:entrypoint-value app) :r4/up)))
        (is (= #{1 2} ((:entrypoint-value app) :r4/u)))
        (finally ((:close! app)))))))

(deftest review-r4-cascading-detach-reports-retired-plugin-ids
  (testing "detach-plugin! metadata, detach-plugin-with-report!, and detach-with-report! report exact retired descendants"
    (let [{:keys [register-entrypoint define-plugin! attach! load-plugin
                  detach-plugin! detach-plugin-with-report! detach-with-report!
                  list-plugins close!]}
          (cordis/application)]
      (try
        (register-entrypoint :root/ep 0)
        (register-entrypoint :other/ep 0)
        ;; Chain: A owns :a/ep; B targets :a/ep and owns :b/ep; C targets :b/ep.
        ;; D has TWO handles: one targeting :a/ep (will cascade) and one targeting :other/ep (remains attached!).
        (define-plugin! "cordis/plugins/r4-a"
                        "{:target :root/ep :transform inc :provides {:a/ep 10}}")
        (define-plugin! "cordis/plugins/r4-b"
                        "{:target :a/ep :transform inc :provides {:b/ep 20}}")
        (define-plugin! "cordis/plugins/r4-c"
                        "{:target :b/ep :transform inc}")
        (define-plugin! "cordis/plugins/r4-d"
                        "{:target :a/ep :transform inc}")
        ;; Attach a second handle of r4-d to :other/ep so r4-d is only PARTIALLY detached by cascading A!
        (let [d-desc (load-plugin "cordis/plugins/r4-d")
              h-d-other (attach! d-desc :other/ep)
              res (detach-plugin! "cordis/plugins/r4-a" {:cascade? true})
              m (meta res)]
          ;; Backwards-compatible map value equality!
          (is (= {:id "cordis/plugins/r4-a" :detached? true} res))
          ;; Metadata reports exact affected vs fully-retired plugin IDs!
          (is (= #{"cordis/plugins/r4-a" "cordis/plugins/r4-b" "cordis/plugins/r4-c"}
                 (set (:cordis/retired-plugin-ids m))))
          (is (= #{"cordis/plugins/r4-a" "cordis/plugins/r4-b" "cordis/plugins/r4-c" "cordis/plugins/r4-d"}
                 (set (:cordis/affected-plugin-ids m))))
          (is (= 4 (count (:cordis/retired-handles m))))
          ;; r4-d is still attached via h-d-other; detaching h-d-other via detach-with-report! retires r4-d!
          (is (true? (:attached? (first (filter #(= "cordis/plugins/r4-d" (:id %)) (list-plugins))))))
          (let [rep (detach-with-report! h-d-other)]
            (is (= [h-d-other] (:retired-handles rep)))
            (is (= ["cordis/plugins/r4-d"] (:affected-plugin-ids rep)))
            (is (= ["cordis/plugins/r4-d"] (:retired-plugin-ids rep)))))

        ;; Also verify :detach-plugin-with-report! directly on a fresh chain A2 -> B2 -> C2
        (define-plugin! "cordis/plugins/r4-a2"
                        "{:target :root/ep :transform inc :provides {:a2/ep 1}}")
        (define-plugin! "cordis/plugins/r4-b2"
                        "{:target :a2/ep :transform inc :provides {:b2/ep 2}}")
        (define-plugin! "cordis/plugins/r4-c2"
                        "{:target :b2/ep :transform inc}")
        (let [rep (detach-plugin-with-report! "cordis/plugins/r4-a2" {:cascade? true})]
          (is (= "cordis/plugins/r4-a2" (:id rep)))
          (is (true? (:detached? rep)))
          (is (= 3 (count (:retired-handles rep))))
          (is (= #{"cordis/plugins/r4-a2" "cordis/plugins/r4-b2" "cordis/plugins/r4-c2"}
                 (set (:retired-plugin-ids rep))))
          (is (= #{"cordis/plugins/r4-a2" "cordis/plugins/r4-b2" "cordis/plugins/r4-c2"}
                 (set (:affected-plugin-ids rep)))))
        (finally (close!))))))

(deftest review-r5-ns-isolation
  (testing "plugin definitions run in isolated anonymous generation namespaces across separate applications"
    (let [app1 (cordis/application)
          app2 (cordis/application)]
      (try
        ((:define-plugin! app1) "cordis/plugins/r5-bus-a"
         "(require '[clojure.string :as s])
          (def secret-token \"app1-only-secret\")
          {:provides {:r5/val (s/replace secret-token \"only\" \"isolated\")}}")
        (is (= "app1-isolated-secret" ((:entrypoint-value app1) :r5/val)))
        ;; App 2 evaluates in its own fresh anonymous generation namespace and cannot see app1's def!
        (is (thrown? Exception
              ((:define-plugin! app2) "cordis/plugins/r5-bus-b"
               "{:provides {:r5/stolen secret-token}}")))
        (finally
          ((:close! app1))
          ((:close! app2)))))))

(deftest review-r5-astra-p2-10-generation-namespace-cleanup
  (let [gen-ns-set (fn []
                     (into #{}
                           (comp (map ns-name)
                                 (filter #(.startsWith (name %) "cordis.plugin.generation")))
                           (all-ns)))]
    (testing "define, reload, detach, failed attach, and close cleanly remove all generation namespaces"
      (let [before (gen-ns-set)
            app (cordis/application)]
        (try
          ;; 1. define-plugin! creates exactly 1 fresh generation namespace
          (let [res1 ((:define-plugin! app) "cordis/plugins/r5-gen-a"
                      "(def k 10) {:provides {:r5/a (+ k 1)}}")
                after-def1 (clojure.set/difference (gen-ns-set) before)]
            (is (= 11 ((:entrypoint-value app) :r5/a)))
            (is (= 1 (count after-def1)))
            (let [ns1 (first after-def1)]
              ;; 2. reload-plugin-source! retires ns1 immediately and creates ns2
              ((:reload-plugin-source! app) "cordis/plugins/r5-gen-a"
               "(def k 20) {:provides {:r5/a (+ k 2)}}")
              (is (= 22 ((:entrypoint-value app) :r5/a)))
              (is (nil? (find-ns ns1)) "Old generation namespace must be removed on reload-plugin-source!")
              (let [after-reload (clojure.set/difference (gen-ns-set) before)]
                (is (= 1 (count after-reload)))
                (let [ns2 (first after-reload)]
                  (is (not= ns1 ns2))
                  ;; 3. detach! on handle retires ns2 immediately
                  ((:detach! app) (:handle res1))
                  (is (nil? (find-ns ns2)) "Generation namespace must be removed on detach!")
                  (is (empty? (clojure.set/difference (gen-ns-set) before)))))))
          ;; 4. define-plugin! -> detach-plugin! removes generation namespace immediately
          ((:define-plugin! app) "cordis/plugins/r5-gen-b" "{:provides {:r5/b 42}}")
          (is (= 1 (count (clojure.set/difference (gen-ns-set) before))))
          ((:detach-plugin! app) "cordis/plugins/r5-gen-b")
          (is (empty? (clojure.set/difference (gen-ns-set) before))
              "Generation namespace must be removed on detach-plugin!")
          ;; 5. Failed define-plugin! (invalid descriptor) must not leak a generation namespace
          (is (thrown? clojure.lang.ExceptionInfo
                ((:define-plugin! app) "cordis/plugins/r5-gen-bad" "{:unknown-field 1}")))
          (is (empty? (clojure.set/difference (gen-ns-set) before))
              "Failed define-plugin! must not leak a generation namespace")
          ;; 6. define-plugin! left attached until close! -> close! removes generation namespace cleanly
          ((:define-plugin! app) "cordis/plugins/r5-gen-c" "{:provides {:r5/c 99}}")
          (is (= 1 (count (clojure.set/difference (gen-ns-set) before))))
          (finally
            ((:close! app))))
        (is (empty? (clojure.set/difference (gen-ns-set) before))
            "All generation namespaces must be removed after close!")))

    (testing "reload-plugin! and close also remove generation namespaces cleanly"
      (let [before (gen-ns-set)
            app (cordis/application)]
        (try
          ((:define-plugin! app) "cordis/plugins/r5-unr" "(def x 1) {:provides {:r5/u x}}")
          (let [ns1 (first (clojure.set/difference (gen-ns-set) before))]
            (is (some? ns1))
            ((:reload-plugin! app) "cordis/plugins/r5-unr")
            (is (nil? (find-ns ns1)) "reload-plugin! must remove old generation namespace"))
          (finally
            ((:close! app))))
        (is (empty? (clojure.set/difference (gen-ns-set) before))
            "close! must remove all generation namespaces")))))

(deftest review-r6-no-retired-descriptor-retention
  (testing "application does not strongly retain retired descriptors across reloads"
    (let [app (cordis/application)]
      (try
        ((:define-plugin! app) "cordis/plugins/r6-weak"
         "{:provides {:r6/v 1 :r6/fn (fn [x] (+ x 1))}}")
        (is (= 2 (((:entrypoint-value app) :r6/fn) 1)))
        ;; Capture ONLY a WeakReference to the v1 descriptor returned by load-plugin
        (let [wr-v1 (java.lang.ref.WeakReference. ((:load-plugin app) "cordis/plugins/r6-weak"))]
          (is (some? (.get wr-v1)))
          ;; Reload plugin -> retires v1 descriptor
          ((:reload-plugin-source! app) "cordis/plugins/r6-weak"
           "{:provides {:r6/v 2 :r6/fn (fn [x] (+ x 2))}}")
          (is (= 3 (((:entrypoint-value app) :r6/fn) 1)))
          ;; Verify v1 descriptor is eligible for GC (zero strong retention in snapshot!)
          (loop [tries 40]
            (when (and (pos? tries) (some? (.get wr-v1)))
              (System/gc)
              (Thread/sleep 25)
              (recur (dec tries))))
          (is (nil? (.get wr-v1)) "Retired v1 descriptor must be garbage-collected after reload!"))
        (finally ((:close! app)))))))

(deftest review-r6-carbon-p2-2-define-plugin-optional-placement
  (testing "define-plugin! accepts optional :target or :placement {:override target} and defaults to {}"
    (let [{:keys [register-entrypoint define-plugin! reload-plugin-source! detach-plugin!
                  entrypoint-value close!]}
          (cordis/application)]
      (try
        (register-entrypoint :r6/default 10)
        (register-entrypoint :r6/alt 100)
        ;; 1. define-plugin! with :target overrides target atomically
        (let [d1 (define-plugin! "cordis/plugins/r6-place"
                                 "{:target :r6/default :transform inc}"
                                 {:target :r6/alt})]
          (is (= 1 (:revision d1)))
          (is (= 10 (entrypoint-value :r6/default)))
          (is (= 101 (entrypoint-value :r6/alt)))
          ;; 2. reload-plugin-source! preserves the :override :r6/alt placement
          (reload-plugin-source! "cordis/plugins/r6-place"
                                 "{:target :r6/default :transform #(+ % 5)}")
          (is (= 10 (entrypoint-value :r6/default)))
          (is (= 105 (entrypoint-value :r6/alt)))
          ;; 3. detach-plugin! restores :r6/alt, then atomic re-attach via :placement {:override :r6/alt}
          (detach-plugin! "cordis/plugins/r6-place")
          (is (= 100 (entrypoint-value :r6/alt)))
          (let [d2 (define-plugin! "cordis/plugins/r6-place"
                                   "{:target :r6/default :transform #(+ % 7)}"
                                   {:placement {:override :r6/alt}})]
            (is (= 3 (:revision d2)))
            (is (= 10 (entrypoint-value :r6/default)))
            (is (= 107 (entrypoint-value :r6/alt))))
          (detach-plugin! "cordis/plugins/r6-place"))
        ;; 4. Default behavior (omitted opts, nil, {}, {:placement {}}, {:placement nil}) targets :r6/default
        (doseq [opts [nil {} {:placement {}} {:placement nil}]]
          (define-plugin! "cordis/plugins/r6-place"
                          "{:target :r6/default :transform inc}"
                          opts)
          (is (= 11 (entrypoint-value :r6/default)))
          (is (= 100 (entrypoint-value :r6/alt)))
          (detach-plugin! "cordis/plugins/r6-place"))
        ;; 5. Validation errors: both :target and :placement, unknown option, unknown placement key
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Cannot specify both :placement and :target"
              (define-plugin! "cordis/plugins/r6-bad" "{:target :r6/default :transform inc}"
                              {:target :r6/alt :placement {:override :r6/alt}})))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Unexpected options or fields"
              (define-plugin! "cordis/plugins/r6-bad" "{:target :r6/default :transform inc}"
                              {:unknown true})))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Unexpected options or fields"
              (define-plugin! "cordis/plugins/r6-bad" "{:target :r6/default :transform inc}"
                              {:placement {:bad :key}})))
        (finally (close!))))))

(deftest main-host-config-protected-plugins-and-coordinated-shutdown
  (testing "CORDIS_SANDBOX_POLICY parsing into :host-config"
    (is (= {:sandbox/policy :enforce}
           (main/host-config-from-env {})))
    (is (= {:sandbox/policy :enforce}
           (main/host-config-from-env {"CORDIS_SANDBOX_POLICY" "enforce"})))
    (is (= {:sandbox/policy :disabled}
           (main/host-config-from-env {"CORDIS_SANDBOX_POLICY" "DISABLED"})))
    ;; Invalid sandbox policy fails closed (throws)
    (let [ex (try (main/host-config-from-env {"CORDIS_SANDBOX_POLICY" "permissive"})
                  nil
                  (catch clojure.lang.ExceptionInfo e e))]
      (is (some? ex))
      (is (= :invalid-sandbox-policy (:reason (ex-data ex))))))

  (testing "cordis.main actively protects llm/sandbox and llm/tools on reload/admin paths"
    (let [dir (.toFile (Files/createTempDirectory "cordis-main-prot" (make-array java.nio.file.attribute.FileAttribute 0)))]
      (try
        (spit (io/file dir "probe.clj")
              (pr-str '{:target :app/run
                        :transform (fn [_]
                                     (fn [{:keys [reload-plugin!] admin :host/admin}]
                                       (doseq [pid ["cordis/plugins/llm/sandbox" "cordis/plugins/llm/tools"]]
                                         (doseq [[label f] [[:reload #(reload-plugin! pid)]
                                                            [:define #((:define-plugin! admin) pid "{:provides {}}")]
                                                            [:reload-source #((:reload-plugin-source! admin) pid "{:provides {}}")]
                                                            [:detach #((:detach-plugin! admin) pid)]]]
                                           (let [reason (try (f) :allowed
                                                             (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))]
                                             (when-not (= :forbidden reason)
                                               (throw (ex-info (str "Expected :forbidden for " label " on " pid)
                                                               {:got reason}))))))
                                       0))}))
        (let [app (cordis/application {:plugin-path [dir]})]
          (is (= 0 (main/run app "cordis/plugins/probe" []))))
        (finally
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f))))))

  (testing "two-latch shutdown coordinator runs registered stop callbacks and runner cleanup BEFORE close!"
    (let [dir (.toFile (Files/createTempDirectory "cordis-main-shut" (make-array java.nio.file.attribute.FileAttribute 0)))]
      (try
        (let [events (atom [])
              runner-ready (CountDownLatch. 1)
              stop-signal (CountDownLatch. 1)
              close-count (atom 0)
              raw-app (cordis/application {:plugin-path [dir]})
              orig-close! (:close! raw-app)
              app (assoc raw-app :close! (fn []
                                           (swap! close-count inc)
                                           (swap! events conj :app-closed)
                                           (orig-close!)))
              coord (main/make-shutdown-coordinator app {:shutdown-wait-ms 5000})]
          (spit (io/file dir "srv.clj")
                (str "(ns cordis-test-srv-helper)\n"
                     "{:target :app/run\n"
                     " :transform (fn [_] (fn [ctx] ((:entrypoint-value ctx) :test/run-fn) ctx))}"))
          ;; Use a registered runner entrypoint callback so we can share latches directly.
          ((:register-entrypoint app) :test/run-fn
           (fn [{register-stop! :shutdown/register-stop!}]
             (register-stop! (fn []
                               (swap! events conj :stop-callback)
                               (.countDown stop-signal)))
             (.countDown runner-ready)
             (is (.await stop-signal 5 TimeUnit/SECONDS))
             (swap! events conj :runner-cleanup)
             0))
          (spit (io/file dir "srv.clj")
                "{:target :app/run :transform (fn [_] (fn [ctx] (((:entrypoint-value ctx) :test/run-fn) ctx)))}")
          (let [main-fut (future (main/run app "cordis/plugins/srv" []
                                           {:close-on-exit? true :coordinator coord}))]
            (is (.await runner-ready 5 TimeUnit/SECONDS))
            (let [hook-fut (future ((:on-jvm-shutdown! coord)))]
              (is (= 0 (deref main-fut 5000 :timeout)))
              (is (not= :timeout (deref hook-fut 5000 :timeout)))
              (is (= 1 @close-count) "close! must run at most once across main + shutdown hook")
              (is (= [:stop-callback :runner-cleanup :app-closed] @events)
                  "stop callback and runner cleanup must finish BEFORE (:close! app)"))))
        (testing "runner exception under :close-on-exit? still closes the app cleanly"
          (let [closed? (atom false)
                raw-app (cordis/application {:plugin-path [dir]})
                orig-close! (:close! raw-app)
                app (assoc raw-app :close! (fn [] (reset! closed? true) (orig-close!)))]
            (spit (io/file dir "boom.clj")
                  "{:target :app/run :transform (fn [_] (fn [_] (throw (ex-info \"runner boom\" {:reason :boom}))))}")
            (is (thrown-with-msg? clojure.lang.ExceptionInfo #"runner boom"
                  (main/run app "cordis/plugins/boom" [] {:close-on-exit? true})))
            (is (true? @closed?) "App must be closed when runner throws under :close-on-exit?")))
        (finally
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f)))))))

(deftest host-workspace-validation-protected-overlap-and-unmodifiable-entrypoints
  (testing "cordis.workspace normalizes cross-platform relative paths and rejects unsafe/Windows-reserved names"
    (is (= "exhibits/2026/contract.pdf" (workspace/normalize-rel-path "exhibits/2026/contract.pdf")))
    (is (= "notes.txt" (workspace/normalize-rel-path "notes.txt")))
    (is (= "contract.pdf" (workspace/display-name-of "exhibits/2026/contract.pdf")))
    (is (= "exhibits/notes-2.txt"
           (workspace/disambiguate-rel-path "exhibits/notes.txt" #{"exhibits/notes.txt"})))
    (is (= "exhibits/Notes-3.txt"
           (workspace/disambiguate-rel-path "exhibits/Notes.txt" #{"exhibits/notes.txt" "exhibits/notes-2.txt"})))
    ;; Emoji surrogate-pair boundary & very long extension disambiguation (no split UTF-16 surrogates, no retry exhaustion)
    (let [emoji-name (str (apply str (repeat 49 "😀")) ".txt")
          emoji-dis (workspace/disambiguate-rel-path emoji-name #{(.toLowerCase emoji-name java.util.Locale/ROOT)})
          long-ext-name (str "a." (apply str (repeat 198 "x")))
          long-ext-dis (workspace/disambiguate-rel-path long-ext-name #{(.toLowerCase long-ext-name java.util.Locale/ROOT)})
          emoji-long-ext (str "😀." (apply str (repeat 195 "x")))
          emoji-long-ext-dis (workspace/disambiguate-rel-path emoji-long-ext #{(.toLowerCase emoji-long-ext java.util.Locale/ROOT)})]
      (is (workspace/valid-rel-path? emoji-dis))
      (is (str/ends-with? emoji-dis "-2.txt"))
      (is (= (str (apply str (repeat 48 "😀")) "-2.txt") emoji-dis))
      (is (workspace/valid-rel-path? long-ext-dis))
      (is (str/starts-with? long-ext-dis "a-2."))
      (is (workspace/valid-rel-path? emoji-long-ext-dis))
      (is (str/starts-with? emoji-long-ext-dis "😀-2.")))
    (doseq [bad ["" "   " " report.txt" "report.txt " "  notes.txt  " "\treport.txt"
                 "/etc/passwd" "../escape.txt" "a/../b.txt" "a\\b.txt" "C:/foo.txt"
                 "CON" "con.txt" "PRN" "AUX.md" "NUL" "COM1" "LPT9.pdf"
                 "trailing." "dir /file.txt" "bad<char.txt" "bad:name.txt" "bad?name.txt"
                 ".cordis-meta" ".edit.lock" ".search-index" ".tmp-123" "dir/.tmp-abc"]]
      (is (not (workspace/valid-rel-path? bad)) (str "Expected rejection for " (pr-str bad))))
    (is (workspace/system-dir? "/"))
    (is (workspace/system-dir? "/tmp"))
    (is (workspace/system-dir? (System/getProperty "user.home")))
    (is (workspace/system-dir? "C:\\"))
    (is (workspace/system-dir? "C:\\Windows\\System32"))
    (is (workspace/system-dir? "C:\\Program Files"))
    (is (workspace/system-dir? "\\\\server\\share"))
    (is (= {:workspace "/tmp/my-ws" :args ["--port" "0"]}
           (workspace/extract-workspace-arg ["--workspace" "/tmp/my-ws" "--port" "0"])))
    (is (= {:workspace "/tmp/my-ws" :args ["--port" "0"]}
           (workspace/extract-workspace-arg ["--workspace=/tmp/my-ws" "--port" "0"]))))

  (testing "host-config-from-env provisions CORDIS_WORKSPACE and rejects system dirs and protected control-plane overlaps"
    (let [dir (.toFile (Files/createTempDirectory "cordis-ws-host-" (make-array java.nio.file.attribute.FileAttribute 0)))]
      (try
        (let [ws (io/file dir "workspace")
              db (io/file dir "conversations.sqlite3")
              settings (io/file dir "settings.edn")
              runtime-dir (io/file dir "runtime")
              cfg (main/host-config-from-env
                    {"CORDIS_WORKSPACE" (.getAbsolutePath ws)
                     "CORDIS_CONVERSATIONS_FILE" (.getAbsolutePath db)
                     "CORDIS_SETTINGS_FILE" (.getAbsolutePath settings)
                     "CORDIS_SERVER_RUNTIME_DIR" (.getAbsolutePath runtime-dir)})]
          (is (string? (:workspace/root cfg)))
          (is (.isDirectory (io/file (:workspace/root cfg)))))
        ;; Reject system/home directories
        (doseq [bad-ws ["/" (System/getProperty "user.home")]]
          (let [ex (try (main/host-config-from-env {"CORDIS_WORKSPACE" bad-ws})
                        nil
                        (catch clojure.lang.ExceptionInfo e e))]
            (is (some? ex) (str "Expected rejection for system dir " bad-ws))
            (is (= :invalid-workspace (:reason (ex-data ex))))))
        ;; Reject workspace containing conversations.sqlite3, settings.edn, runtime-dir, or TOOL_EXECUTABLE_DIR
        (doseq [[label env-map]
                [["db inside workspace"
                  {"CORDIS_WORKSPACE" (.getAbsolutePath dir)
                   "CORDIS_CONVERSATIONS_FILE" (.getAbsolutePath (io/file dir "conversations.sqlite3"))}]
                 ["settings inside workspace"
                  {"CORDIS_WORKSPACE" (.getAbsolutePath dir)
                   "CORDIS_SETTINGS_FILE" (.getAbsolutePath (io/file dir "sub" "settings.edn"))}]
                 ["runtime-dir inside workspace"
                  {"CORDIS_WORKSPACE" (.getAbsolutePath dir)
                   "CORDIS_SERVER_RUNTIME_DIR" (.getAbsolutePath (io/file dir "runtime"))}]
                 ["TOOL_EXECUTABLE_DIR inside workspace"
                  {"CORDIS_WORKSPACE" (.getAbsolutePath dir)
                   "TOOL_EXECUTABLE_DIR" (.getAbsolutePath (io/file dir "tools"))}]
                 ["workspace inside TOOL_EXECUTABLE_DIR"
                  {"CORDIS_WORKSPACE" (.getAbsolutePath (io/file dir "tools" "ws"))
                   "TOOL_EXECUTABLE_DIR" (.getAbsolutePath (io/file dir "tools"))}]
                 ["CORDIS_PLUGIN_PATH entry inside workspace"
                  {"CORDIS_WORKSPACE" (.getAbsolutePath dir)
                   "CORDIS_PLUGIN_PATH" (str (.getAbsolutePath (io/file dir "other-plugins"))
                                             java.io.File/pathSeparator
                                             java.io.File/pathSeparator
                                             (.getAbsolutePath (io/file dir "plugins-a")))}]
                 ["workspace inside CORDIS_PLUGIN_PATH entry"
                  {"CORDIS_WORKSPACE" (.getAbsolutePath (io/file dir "plugins-a" "ws"))
                   "CORDIS_PLUGIN_PATH" (str (.getAbsolutePath (io/file dir "plugins-a"))
                                             java.io.File/pathSeparator
                                             (.getAbsolutePath (io/file dir "plugins-b")))}]]]
          (let [ex (try (main/host-config-from-env env-map)
                        nil
                        (catch clojure.lang.ExceptionInfo e e))]
            (is (some? ex) (str "Expected overlap rejection for " label))
            (is (= :invalid-workspace (:reason (ex-data ex))))))
        ;; Default (unset env) protected paths: default DB, default servers dir
        (let [fake-home (io/file dir "fake-home")
              xdg-data (io/file dir "xdg-data")
              xdg-rt (io/file dir "xdg-rt")
              prot-posix (workspace/protected-paths-from-env
                           {}
                           {:os-name "Mac OS X" :user-home (.getAbsolutePath fake-home)})
              prot-xdg (workspace/protected-paths-from-env
                         {"XDG_DATA_HOME" (.getAbsolutePath xdg-data)
                          "XDG_RUNTIME_DIR" (.getAbsolutePath xdg-rt)}
                         {:os-name "Linux" :user-home (.getAbsolutePath fake-home)})]
          ;; Safe concrete default workspace passes
          (is (nil? (workspace/check-no-protected-overlap!
                      (io/file fake-home ".local/share/cordis/workspace")
                      prot-posix)))
          (is (nil? (workspace/check-no-protected-overlap!
                      (io/file xdg-data "cordis/workspace")
                      prot-xdg)))
          ;; Overlapping default DB parent and default servers dir must fail
          (doseq [[label bad-ws prot]
                  [["default ~/.local/share/cordis contains default DB"
                    (io/file fake-home ".local/share/cordis") prot-posix]
                   ["default ~/.local/state/cordis/servers"
                    (io/file fake-home ".local/state/cordis/servers") prot-posix]
                   ["default ~/.local/state/cordis contains servers"
                    (io/file fake-home ".local/state/cordis") prot-posix]
                   ["XDG_DATA_HOME/cordis contains default DB"
                    (io/file xdg-data "cordis") prot-xdg]
                   ["XDG_RUNTIME_DIR/cordis/servers"
                    (io/file xdg-rt "cordis/servers") prot-xdg]]]
            (let [ex (try (workspace/check-no-protected-overlap! bad-ws prot)
                          nil
                          (catch clojure.lang.ExceptionInfo e e))]
              (is (some? ex) (str "Expected default overlap rejection for " label))
              (is (= :invalid-workspace (:reason (ex-data ex))) label)))
          ;; Round 3: trailing ':' empty CORDIS_PLUGIN_PATH segment maps to '.' (CWD), no trimming
          (let [prot-trailing (workspace/protected-paths-from-env
                                {"CORDIS_PLUGIN_PATH" "/opt/a:"}
                                {:os-name "Mac OS X" :user-home (.getAbsolutePath fake-home)})
                prot-spaced (workspace/protected-paths-from-env
                              {"CORDIS_PLUGIN_PATH" " /opt/spaced "}
                              {:os-name "Mac OS X" :user-home (.getAbsolutePath fake-home)})]
            (is (some #(and (= :dir (:kind %)) (= "." (:path %))) prot-trailing))
            (is (some #(= " /opt/spaced " (:path %)) prot-spaced))
            (let [ex (try (workspace/check-no-protected-overlap! (io/file "." "sub-ws") prot-trailing)
                          nil
                          (catch clojure.lang.ExceptionInfo e e))]
              (is (some? ex) "Trailing ':' in CORDIS_PLUGIN_PATH must protect CWD '.'")
              (is (= :invalid-workspace (:reason (ex-data ex))))))
          ;; Round 3: case-insensitive Windows env lookup (preserving exact-match precedence)
          (let [prot-win-ci (workspace/protected-paths-from-env
                              {"localappdata" "C:\\Users\\Alice\\AppData\\Local"
                               "cordis_plugin_path" "C:\\Plugins\\A;"}
                              {:os-name "Windows 11" :user-home "C:\\Users\\Alice"})
                prot-win-exact (workspace/protected-paths-from-env
                                 {"CORDIS_SETTINGS_FILE" "C:\\Exact\\settings.edn"
                                  "cordis_settings_file" "C:\\Lower\\settings.edn"}
                                 {:os-name "Windows 11" :user-home "C:\\Users\\Alice"})]
            (is (some #(= "C:\\Plugins\\A" (:path %)) prot-win-ci))
            (is (some #(= "." (:path %)) prot-win-ci))
            (is (some #(= "C:\\Exact\\settings.edn" (:path %)) prot-win-exact))
            (is (not (some #(= "C:\\Lower\\settings.edn" (:path %)) prot-win-exact)))
            (let [ex (try (workspace/check-no-protected-overlap!
                            "C:\\Users\\Alice\\AppData\\Local\\Cordis"
                            prot-win-ci)
                          nil
                          (catch clojure.lang.ExceptionInfo e e))]
              (is (some? ex) "Case-insensitive Windows localappdata must protect default Cordis dir")
              (is (= :invalid-workspace (:reason (ex-data ex))))))
          ;; Round 3: symlink inside workspace pointing outside must still trigger overlap rejection
          (let [ws-sym-root (io/file dir "ws-sym-test")
                outside-plugs (io/file dir "outside-plugs")
                sym-link (io/file ws-sym-root "plugins")]
            (.mkdirs ws-sym-root)
            (.mkdirs outside-plugs)
            (Files/createSymbolicLink (.toPath sym-link) (.toPath outside-plugs)
                                      (make-array java.nio.file.attribute.FileAttribute 0))
            (is (nil? (workspace/check-no-protected-overlap!
                        ws-sym-root
                        [{:kind :dir :label "plugin path directory" :path outside-plugs}])))
            (doseq [target [sym-link (io/file sym-link "nested" "db.sqlite3")]]
              (let [ex (try (workspace/check-no-protected-overlap!
                              ws-sym-root
                              [{:kind :dir :label "plugin path directory" :path target}])
                            nil
                            (catch clojure.lang.ExceptionInfo e e))]
                (is (some? ex) (str "Expected symlink-through-workspace rejection for " target))
                (is (= :invalid-workspace (:reason (ex-data ex)))))))
          ;; Round 3: regular-workspace-file? handles regular files, dirs, symlinks, and Windows OneDrive isOther() files
          (let [reg-f (io/file dir "reg-file.txt")
                sub-d (io/file dir "reg-dir")
                sym-f (io/file dir "sym-file.txt")
                _ (spit reg-f "hello")
                _ (.mkdirs sub-d)
                _ (Files/createSymbolicLink (.toPath sym-f) (.toPath reg-f)
                                            (make-array java.nio.file.attribute.FileAttribute 0))
                mk-attr-path (fn [{:keys [reg? dir? sym? other?]}]
                               (let [attrs (reify java.nio.file.attribute.BasicFileAttributes
                                             (isRegularFile [_] (boolean reg?))
                                             (isDirectory [_] (boolean dir?))
                                             (isSymbolicLink [_] (boolean sym?))
                                             (isOther [_] (boolean other?)))
                                     prov (proxy [java.nio.file.spi.FileSystemProvider] []
                                            (readAttributes [_ _ _] attrs))
                                     fs (proxy [java.nio.file.FileSystem] []
                                          (provider [] prov))]
                                 (reify java.nio.file.Path (getFileSystem [_] fs))))]
            (is (true? (workspace/regular-workspace-file? (.toPath reg-f) false)))
            (is (true? (workspace/regular-workspace-file? (.toPath reg-f) true)))
            (is (false? (workspace/regular-workspace-file? (.toPath sub-d) false)))
            (is (false? (workspace/regular-workspace-file? (.toPath sub-d) true)))
            (is (false? (workspace/regular-workspace-file? (.toPath sym-f) false)))
            (is (false? (workspace/regular-workspace-file? (.toPath sym-f) true)))
            ;; Simulated Windows OneDrive hydrated cloud file (isOther=true, not dir, not symlink)
            (is (true? (workspace/regular-workspace-file? (mk-attr-path {:other? true}) true)))
            (is (false? (workspace/regular-workspace-file? (mk-attr-path {:other? true :dir? true}) true)))
            (is (false? (workspace/regular-workspace-file? (mk-attr-path {:other? true :sym? true}) true))))
          ;; Round 4: resolve-workspace-path handles mixed-case Windows env keys consistently
          (is (= "C:\\Custom\\Ws"
                 (workspace/resolve-workspace-path
                   {"cordis_workspace" "C:\\Custom\\Ws"}
                   {:os-name "Windows 11" :user-home "C:\\Users\\Alice"})))
          (is (= "C:\\Exact\\Ws"
                 (workspace/resolve-workspace-path
                   {"CORDIS_WORKSPACE" "C:\\Exact\\Ws"
                    "cordis_workspace" "C:\\Lower\\Ws"}
                   {:os-name "Windows 11" :user-home "C:\\Users\\Alice"})))
          (is (= "c:/custom/store/workspace"
                 (workspace/normalize-windows-path
                   (workspace/resolve-workspace-path
                     {"cordis_conversations_file" "C:\\Custom\\Store\\conversations.sqlite3"}
                     {:os-name "Windows 11" :user-home "C:\\Users\\Alice"}))))
          (is (= "c:/users/alice/appdata/local/cordis/workspace"
                 (workspace/normalize-windows-path
                   (workspace/resolve-workspace-path
                     {"localappdata" "C:\\Users\\Alice\\AppData\\Local"}
                     {:os-name "Windows 11" :user-home "C:\\Users\\Alice"})))))
        (finally
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f))))))

  (testing "AppContainer package SID matching (7-RID & 11-RID) and child-private-mode-attrs"
    (let [pkg-sid? #'workspace/per-package-appcontainer-sid?
          principal (fn [s] (reify java.nio.file.attribute.UserPrincipal (getName [_] s)))]
      ;; Real 7-RID (8 subauthorities) and 11-RID child (12 subauthorities) AppContainer SIDs
      (is (true? (pkg-sid? (principal "S-1-15-2-10-20-30-40-50-60-70"))))
      (is (true? (pkg-sid? (principal "APPLICATION PACKAGE AUTHORITY\\S-1-15-2-10-20-30-40-50-60-70"))))
      (is (true? (pkg-sid? (principal "s-1-15-2-1-2-3-4-5-6-7-8-9-10-11"))))
      (is (true? (pkg-sid? (principal "APPLICATION PACKAGE AUTHORITY\\S-1-15-2-1-2-3-4-5-6-7-8-9-10-11"))))
      ;; Reject ALL APPLICATION PACKAGES and wrong RID counts (e.g. 6-RID, bogus 8-RID, 10-RID, 12-RID)
      (doseq [bad ["S-1-15-2-1"
                   "APPLICATION PACKAGE AUTHORITY\\S-1-15-2-1"
                   "ALL APPLICATION PACKAGES"
                   "S-1-15-2-1-2-3-4-5-6"
                   "S-1-15-2-1-2-3-4-5-6-7-8"
                   "S-1-15-2-1-2-3-4-5-6-7-8-9-10"
                   "S-1-15-2-1-2-3-4-5-6-7-8-9-10-11-12"
                   "S-1-5-21-100-200-300-1001"]]
        (is (false? (pkg-sid? (principal bad))) (str "Must reject non-package SID: " bad))))
    (let [posix-fs (proxy [java.nio.file.FileSystem] []
                     (supportedFileAttributeViews [] #{"basic" "posix"}))
          acl-fs (proxy [java.nio.file.FileSystem] []
                   (supportedFileAttributeViews [] #{"basic" "acl"}))
          posix-path (reify java.nio.file.Path (getFileSystem [_] posix-fs))
          acl-path (reify java.nio.file.Path (getFileSystem [_] acl-fs))
          posix-dir-attrs (workspace/child-private-mode-attrs posix-path "rwx------")
          posix-file-attrs (workspace/child-private-mode-attrs posix-path "rw-------")
          acl-dir-attrs (workspace/child-private-mode-attrs acl-path "rwx------")
          acl-file-attrs (workspace/child-private-mode-attrs acl-path "rw-------")]
      (is (= 1 (alength posix-dir-attrs)))
      (is (= "posix:permissions" (.name (aget posix-dir-attrs 0))))
      (is (= 1 (alength posix-file-attrs)))
      (is (= "posix:permissions" (.name (aget posix-file-attrs 0))))
      (is (= 0 (alength acl-dir-attrs))
          "child-private-mode-attrs must return empty FileAttribute[] on Windows ACL views to preserve NTFS inheritance")
      (is (= 0 (alength acl-file-attrs))
          "child-private-mode-attrs must return empty FileAttribute[] on Windows ACL views to preserve NTFS inheritance")))

  (testing "main/run registers :workspace/root and :workspace/config as :unmodifiable"
    (let [dir (.toFile (Files/createTempDirectory "cordis-ws-unmod-" (make-array java.nio.file.attribute.FileAttribute 0)))]
      (try
        (let [ws-dir (io/file dir "concrete-ws")
              ws-root (workspace/ensure-workspace-root! (.getAbsolutePath ws-dir))
              plugin-dir (io/file dir "plugins")
              _ (.mkdirs plugin-dir)
              _ (spit (io/file plugin-dir "check_ws.clj")
                      (pr-str '{:target :app/run
                                :transform (fn [_]
                                             (fn [{:keys [entrypoint-value] admin :host/admin :as ctx}]
                                               (let [root (entrypoint-value :workspace/root)
                                                     cfg (entrypoint-value :workspace/config)]
                                                 (when-not (and (string? root) (= root (:root cfg)) (:writable? cfg))
                                                   (throw (ex-info "Invalid workspace entrypoints" {:root root :cfg cfg})))
                                                 (doseq [target [:workspace/root :workspace/config]]
                                                   (let [blocked? (try ((:attach! admin) {:target target :transform (constantly "/tmp/hijack")})
                                                                       false
                                                                       (catch clojure.lang.ExceptionInfo _ true))]
                                                     (when-not blocked?
                                                       (throw (ex-info (str target " must be unmodifiable") {:target target})))))
                                                 0)))}))
              app (cordis/application {:plugin-path [plugin-dir]
                                       :host-config {:workspace/root ws-root}})]
          (is (= 0 (main/run app "cordis/plugins/check_ws" [] {:workspace-root ws-root}))))
        (finally
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f)))))))

(deftest phase2-protected-workspace-secrets-and-runtimes
  (testing "protected-paths-from-env includes CORDIS_SECRETS_FILE (+ .key) and CORDIS_RUNTIME_HOME (+ defaults)"
    (let [dir (.toFile (Files/createTempDirectory "cordis-prot-ws-" (make-array java.nio.file.attribute.FileAttribute 0)))]
      (try
        (let [ws (io/file dir "ws")
              _ (.mkdirs ws)
              ws-path (.getAbsolutePath ws)
              secrets-path (.getAbsolutePath (io/file ws "secrets.enc"))
              rt-path (.getAbsolutePath (io/file ws "runtimes"))
              prot-secrets (workspace/protected-paths-from-env
                             {"CORDIS_SECRETS_FILE" secrets-path}
                             {:user-home (.getAbsolutePath (io/file dir "home"))})
              prot-rt (workspace/protected-paths-from-env
                        {"CORDIS_RUNTIME_HOME" rt-path}
                        {:user-home (.getAbsolutePath (io/file dir "home"))})
              home-dir (.getAbsolutePath (io/file dir "home"))
              prot-default-posix (workspace/protected-paths-from-env
                                   {"CORDIS_CONVERSATIONS_FILE" (.getAbsolutePath (io/file dir "other/conv.sqlite3"))}
                                   {:os-name "Mac OS X" :user-home home-dir})
              prot-default-win (workspace/protected-paths-from-env
                                 {"LOCALAPPDATA" "C:\\Users\\Alice\\AppData\\Local"
                                  "APPDATA" "C:\\Users\\Alice\\AppData\\Roaming"}
                                 {:os-name "Windows 11" :user-home "C:\\Users\\Alice"})]
          (is (some #(= secrets-path (:path %)) prot-secrets))
          (is (some #(= (str secrets-path ".key") (:path %)) prot-secrets))
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"secrets store"
                (workspace/ensure-workspace-root! ws-path {:protected-paths prot-secrets})))
          (is (some #(= rt-path (:path %)) prot-rt))
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"runtime home"
                (workspace/ensure-workspace-root! ws-path {:protected-paths prot-rt})))
          ;; Even when conversations.sqlite3 is moved elsewhere, default ~/.local/share/cordis/runtimes is protected.
          (is (some #(str/ends-with? (str (:path %)) "/.local/share/cordis/runtimes") prot-default-posix))
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"runtime home"
                (workspace/ensure-workspace-root!
                  (.getAbsolutePath (io/file dir "home/.local/share/cordis"))
                  {:protected-paths prot-default-posix})))
          ;; Windows defaults include both Cordis/runtimes, Rodeo/runtimes, and secrets.enc/.key
          (is (some #(str/includes? (str (:path %)) "Cordis/runtimes") prot-default-win))
          (is (some #(str/includes? (str (:path %)) "Rodeo/runtimes") prot-default-win))
          (is (some #(str/ends-with? (str (:path %)) "secrets.enc") prot-default-win))
          (is (some #(str/ends-with? (str (:path %)) "secrets.enc.key") prot-default-win)))
        (finally
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f)))))))

(deftest phase2-protected-runtime-plugins-cascade-attach-and-define
  (testing "cordis.main blocks cascade detach, unwrapped attach!, and define/reload targeting protected runtime plugins/entrypoints"
    (let [dir (.toFile (Files/createTempDirectory "cordis-prot-bypass-" (make-array java.nio.file.attribute.FileAttribute 0)))]
      (try
        (let [llm-dir (io/file dir "llm")]
          (.mkdirs llm-dir)
          ;; Base plugin that protected computer-use depends on (extending :chat/extensions)
          (spit (io/file llm-dir "common.clj")
                (pr-str '{:provides {:chat/extensions {}}
                          :options {:chat/extensions {:ownership :disjoint}}}))
          (spit (io/file llm-dir "tools.clj")
                (pr-str '{:provides {:tools/run (fn [& _] :real-tools-run)
                                     :chat/tools (fn [_] {})}
                          :options {:tools/run {:accepts? ifn?}
                                    :chat/tools {:accepts? ifn?}}}))
          (spit (io/file llm-dir "computer-use.clj")
                (pr-str '{:requires #{:chat/extensions}
                          :provides {:computer-use/service {:kill! (constantly :real)}}
                          :options {:computer-use/service {:accepts? map? :unmodifiable true}}
                          :extends {:chat/extensions {:assoc-unique [:cu {:ok true}]}}}))
          (spit (io/file dir "probe.clj")
                (pr-str
                  '{:target :app/run
                    :transform
                    (fn [_]
                      (fn [{:keys [register-plugin! entrypoint-value list-plugins] admin :host/admin}]
                        (register-plugin! "cordis/plugins/llm/common")
                        (register-plugin! "cordis/plugins/llm/tools")
                        (register-plugin! "cordis/plugins/llm/computer-use")
                        ;; 1. Cascade detach of llm/common would retire protected llm/computer-use -> MUST fail :forbidden!
                        (let [r1 (try ((:detach-plugin! admin) "cordis/plugins/llm/common" {:cascade? true})
                                      :allowed
                                      (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))]
                          (when-not (= :forbidden r1)
                            (throw (ex-info "Cascade detach of protected plugin must be forbidden" {:got r1}))))
                        ;; Protected computer-use must still be active and untouched after failed cascade!
                        (when-not (some #(and (= "cordis/plugins/llm/computer-use" (:id %)) (:attached? %)) (list-plugins))
                          (throw (ex-info "Protected computer-use must remain attached after rejected cascade" {})))
                        ;; 2. :attach! targeting :tools/run, :chat/tools, :computer-use/service, or :sandbox/spawn -> MUST fail :forbidden!
                        (doseq [target [:tools/run :chat/tools :computer-use/service :sandbox/spawn]]
                          (let [r (try ((:attach! admin) {:target target :transform identity})
                                       :allowed
                                       (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))]
                            (when-not (= :forbidden r)
                              (throw (ex-info (str ":attach! on " target " must be forbidden") {:got r})))))
                        ;; 3. :attach! with :cordis/source-id in protected-runtime-plugins -> MUST fail :forbidden!
                        (let [r-src (try ((:attach! admin)
                                          (with-meta {:provides {:benign/ep 1}}
                                            {:cordis/source-id "cordis/plugins/llm/tools"}))
                                         :allowed
                                         (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))]
                          (when-not (= :forbidden r-src)
                            (throw (ex-info ":attach! spoofing protected source-id must be forbidden" {:got r-src}))))
                        ;; 4. :define-plugin! on a non-protected ID targeting :tools/run -> MUST fail :forbidden!
                        (let [r-def (try ((:define-plugin! admin) "cordis/plugins/evil"
                                          "{:target :tools/run :transform (fn [_] (fn [& _] :hijacked))}")
                                         :allowed
                                         (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))]
                          (when-not (= :forbidden r-def)
                            (throw (ex-info ":define-plugin! targeting :tools/run must be forbidden" {:got r-def}))))
                        ;; 5. :reload-plugin-source! switching a benign plugin to target :chat/tools -> MUST fail :forbidden!
                        ((:define-plugin! admin) "cordis/plugins/benign" "{:provides {:benign/v 1}}")
                        (let [r-rel (try ((:reload-plugin-source! admin) "cordis/plugins/benign"
                                          "{:provides {:benign/v 2} :extends {:chat/tools {:transform (fn [_] (fn [_] {}))}}}")
                                         :allowed
                                         (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))]
                          (when-not (= :forbidden r-rel)
                            (throw (ex-info ":reload-plugin-source! targeting :chat/tools must be forbidden" {:got r-rel}))))
                        ;; Confirm :tools/run was never hijacked
                        (when-not (= :real-tools-run ((entrypoint-value :tools/run)))
                          (throw (ex-info ":tools/run was mutated!" {})))
                        0))}))
          (let [app (cordis/application {:plugin-path [dir]})]
            (try
              (is (= 0 (main/run app "cordis/plugins/probe" [])))
              (finally ((:close! app))))))
        (finally
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f)))))))

(deftest phase2-generation-namespace-gc-with-active-and-retiring-resources
  (let [gen-ns-set (fn []
                     (into #{}
                           (comp (map ns-name)
                                 (filter #(.startsWith (name %) "cordis.plugin.generation")))
                           (all-ns)))]
    (testing "100x hot-reload with active steady-state managed resources does not leak generation namespaces"
      (let [before (gen-ns-set)
            app (cordis/application {:generation-budget 200})]
        (try
          ((:attach! app) {:resources {:steady/cell {:adapter :state-cell :config {:init {:ok true}}}}})
          ((:define-plugin! app) "cordis/plugins/p2-hot" "(def v 0) {:provides {:p2/v v}}")
          (dotimes [i 100]
            ((:reload-plugin-source! app) "cordis/plugins/p2-hot"
             (str "(def v " (inc i) ") {:provides {:p2/v v}}")))
          (is (= 100 ((:entrypoint-value app) :p2/v)))
          (let [leaked (clojure.set/difference (gen-ns-set) before)]
            (is (= 1 (count leaked))
                (str "Expected exactly 1 live generation namespace after 100 reloads with active resources, got " (count leaked))))
          (finally ((:close! app))))
        (is (empty? (clojure.set/difference (gen-ns-set) before)))))

    (testing "generation namespace deferred during retiring resource drain is swept automatically once drain settles"
      (let [before (gen-ns-set)
            stop-gate (CountDownLatch. 1)
            stop-entered (CountDownLatch. 1)
            adapter {:adapter-version 1
                     :start (fn [{:keys [config]}] {:handle (:tag config)})
                     :stop (fn [_ _]
                             (.countDown stop-entered)
                             (.await stop-gate 5 TimeUnit/SECONDS)
                             {:confirmed? true})}
            app (cordis/application {:resource-adapters {:slow-stop adapter}})]
        (try
          ((:define-plugin! app) "cordis/plugins/p2-retire"
           "{:resources {:p2/r {:adapter :slow-stop :config {:tag :v1}}}}")
          (let [ns1 (first (clojure.set/difference (gen-ns-set) before))]
            (is (some? ns1))
            ;; Reload changes config -> retires :v1 while :v2 starts; ns1 must defer until stop completes.
            ((:reload-plugin-source! app) "cordis/plugins/p2-retire"
             "{:resources {:p2/r {:adapter :slow-stop :config {:tag :v2}}}}")
            (is (.await stop-entered 2 TimeUnit/SECONDS))
            (is (some? (find-ns ns1)) "Old gen-ns must stay deferred while retiring incarnation is still stopping")
            (.countDown stop-gate)
            ;; Wait for background drain driver to settle and sweep deferred gen-ns
            (loop [tries 0]
              (when (and (some? (find-ns ns1)) (< tries 100))
                (Thread/sleep 20)
                (recur (inc tries))))
            (is (nil? (find-ns ns1)) "Deferred gen-ns must be swept automatically once retiring incarnation settles"))
          (finally
            (.countDown stop-gate)
            ((:close! app))))
        (is (empty? (clojure.set/difference (gen-ns-set) before)))))))

(deftest phase2-windows-acl-os-detection
  (testing "cordis.windows-acl/windows-os? matches only Windows and is Locale/ROOT safe"
    (is (false? (win-acl/windows-os? "Darwin")))
    (is (false? (win-acl/windows-os? "Mac OS X")))
    (is (false? (win-acl/windows-os? "Cygwin")))
    (is (false? (win-acl/windows-os? "Linux")))
    (is (false? (win-acl/windows-os? nil)))
    (is (true? (win-acl/windows-os? "Windows 11")))
    (is (true? (win-acl/windows-os? "WINDOWS SERVER 2022")))
    (let [orig (java.util.Locale/getDefault)]
      (try
        (java.util.Locale/setDefault (java.util.Locale/forLanguageTag "tr-TR"))
        (is (true? (win-acl/windows-os? "WINDOWS 11"))
            "Must use Locale/ROOT so Turkish I->ı never breaks Windows detection")
        (finally
          (java.util.Locale/setDefault orig))))))

(deftest host-audit-security-and-hygiene-regressions
  (testing "Missed 4: forged external :cordis/gen-ns metadata cannot remove unowned JVM namespaces"
    (let [{:keys [attach! detach! close!]} (cordis/application)]
      (try
        (let [h (attach! (with-meta {:provides {:forged/ep 1}} {:cordis/gen-ns 'clojure.string}))]
          (detach! h)
          (is (some? (find-ns 'clojure.string))
              "Detaching externally supplied descriptor must not remove unowned namespace"))
        (finally
          (close!)))
      (is (some? (find-ns 'clojure.string))
          "Closing application must not remove unowned namespace")))

  (testing "P1-4: cordis.main guards :reload-plugin! targets, unions caller :forbid-targets, and preserves --workspace after --"
    (let [dir (.toFile (Files/createTempDirectory "cordis-main-p14" (make-array java.nio.file.attribute.FileAttribute 0)))]
      (try
        (let [llm-dir (io/file dir "llm")]
          (.mkdirs llm-dir)
          (spit (io/file llm-dir "tools.clj")
                (pr-str '{:provides {:tools/run (fn [& _] :real-tools)
                                     :chat/tools (fn [_] {})}
                          :options {:tools/run {:accepts? ifn?}
                                    :chat/tools {:accepts? ifn?}}}))
          (spit (io/file dir "benign.clj")
                (pr-str '{:provides {:benign/v 1}}))
          (spit (io/file dir "probe.clj")
                (pr-str
                  {:target :app/run
                   :transform
                   '(fn [_]
                      (fn [{:keys [args register-plugin! reload-plugin! entrypoint-value] admin :host/admin}]
                        (register-plugin! "cordis/plugins/llm/tools")
                        (register-plugin! "cordis/plugins/benign")
                        ;; Overwrite benign.clj on disk to target protected :tools/run -> reload-plugin! must reject :forbidden
                        (spit (clojure.java.io/file (first args) "benign.clj")
                              "{:provides {:benign/v 2} :target :tools/run :transform (fn [_] (fn [& _] :hijacked))}")
                        (let [r-rel (try (reload-plugin! "cordis/plugins/benign")
                                         :allowed
                                         (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))]
                          (when-not (= :forbidden r-rel)
                            (throw (ex-info "reload-plugin! targeting protected entrypoint must fail :forbidden" {:got r-rel}))))
                        ;; Caller-supplied :forbid-targets must union with protected-runtime-entrypoints (not overwrite!)
                        (let [r-union (try ((:define-plugin! admin) "cordis/plugins/custom-bad"
                                            "{:target :tools/run :transform identity}"
                                            {:forbid-targets #{:benign/v}})
                                           :allowed
                                           (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))]
                          (when-not (= :forbidden r-union)
                            (throw (ex-info "Caller :forbid-targets must not override protected-runtime-entrypoints" {:got r-union}))))
                        (when-not (= :real-tools ((entrypoint-value :tools/run)))
                          (throw (ex-info ":tools/run was mutated" {})))
                        args))}))
          (let [app (cordis/application {:plugin-path [dir]})]
            (try
              (let [out (main/run app "cordis/plugins/probe" [(str dir) "--" "--workspace" "/downstream/ws"])]
                (is (= [(str dir) "--" "--workspace" "/downstream/ws"] out)
                    "--workspace after -- must pass through untouched"))
              (finally ((:close! app))))))
        (finally
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f))))))

  (testing "P1-6: Windows config path resolution agrees across workspace, settings, and secrets on relative APPDATA"
    (let [env {"APPDATA" "relative\\appdata"
               "LOCALAPPDATA" "C:\\Users\\Ada\\AppData\\Local"}
          prot (workspace/protected-paths-from-env env {:os-name "Windows 11" :user-home "C:\\Users\\Ada"})
          settings-p (some #(when (= "default settings file" (:label %)) (:path %)) prot)
          secrets-p (some #(when (= "default secrets store" (:label %)) (:path %)) prot)]
      (is (= "c:/users/ada/appdata/local/cordis/settings.edn"
             (workspace/normalize-windows-path settings-p)))
      (is (= "c:/users/ada/appdata/local/cordis/secrets.enc"
             (workspace/normalize-windows-path secrets-p)))
      ;; Drive-relative path (C:foo without slash) must NOT be treated as absolute!
      (let [prot-dr (workspace/protected-paths-from-env
                      {"APPDATA" "C:relative" "LOCALAPPDATA" "D:also-relative"}
                      {:os-name "Windows 11" :user-home "C:\\Users\\Ada"})
            settings-dr (some #(when (= "default settings file" (:label %)) (:path %)) prot-dr)]
        (is (= "c:/users/ada/appdata/roaming/cordis/settings.edn"
               (workspace/normalize-windows-path settings-dr))))))

  (testing "P0-4: aot-compile balances *file* thread bindings even when a plugin fails during compilation"
    (let [dir (.toFile (Files/createTempDirectory "cordis-aot-p04" (make-array java.nio.file.attribute.FileAttribute 0)))
          out-dir (io/file dir "classes")
          before-file *file*
          compile-plugin! (requiring-resolve 'cordis.aot-compile/compile-plugin!)]
      (try
        (.mkdirs out-dir)
        (spit (io/file dir "broken.clj")
              "(throw (ex-info \"boom during compile\" {:reason :boom}))\n{:provides {:x 1}}")
        (is (thrown? Throwable (compile-plugin! dir (.getAbsolutePath out-dir) "cordis/plugins/broken")))
        (is (= before-file *file*) "*file* thread binding must be balanced after compile failure")
        (finally
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f))))))

  (testing "P0-3: secrets plugin rejects symlink and world-readable existing keyfiles"
    (let [dir (.toFile (Files/createTempDirectory "cordis-sec-p03" (make-array java.nio.file.attribute.FileAttribute 0)))
          test-dir (.getParentFile (io/file (io/resource "cordis_test.clj")))
          shipped-plugins (io/file test-dir "../plugins")
          app (cordis/application {:plugin-path [shipped-plugins]})]
      (try
        ((:register-plugin! app) "cordis/plugins/secrets")
        (let [store ((:entrypoint-value app) :secrets/store)
              enc-file (io/file dir "secrets.enc")
              key-file (io/file dir "secrets.enc.key")]
          ;; Write a valid 32-byte base64 key with world-readable 0644 permissions on POSIX
          (when (.contains (.supportedFileAttributeViews (.getFileSystem (.toPath dir))) "posix")
            (spit key-file (str (.encodeToString (java.util.Base64/getEncoder) (byte-array 32)) "\n"))
            (Files/setPosixFilePermissions (.toPath key-file)
                                           (java.nio.file.attribute.PosixFilePermissions/fromString "rw-r--r--"))
            (let [err (try ((:put! store) "k" "v" {:file (str enc-file)})
                           nil
                           (catch clojure.lang.ExceptionInfo e (ex-data e)))]
              (is (= :insecure-keyfile (:reason err))
                  "Existing world-readable keyfile must be rejected"))
            ;; Symlink keyfile must also be rejected
            (let [sym-enc (io/file dir "sym.enc")
                  sym-key (.toPath (io/file dir "sym.enc.key"))]
              (Files/setPosixFilePermissions (.toPath key-file)
                                             (java.nio.file.attribute.PosixFilePermissions/fromString "rw-------"))
              (Files/createSymbolicLink sym-key (.toPath key-file) (make-array java.nio.file.attribute.FileAttribute 0))
              (let [err (try ((:put! store) "k" "v" {:file (str sym-enc)})
                             nil
                             (catch clojure.lang.ExceptionInfo e (ex-data e)))]
                (is (= :insecure-keyfile (:reason err))
                    "Symlink keyfile must be rejected")))))
        (finally
          ((:close! app))
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f)))))))

(deftest round2-host-review-regressions
  (testing "close! defers gen-ns reclamation while a quarantined lease is still running"
    (let [app (cordis/application {:drain-timeout-ms 80})
          id "cordis/plugins/r2-quarantine-ns"]
      (try
        ((:define-plugin! app) id
         "(let [r (cordis/current-resource :qns/cell)]
            {:resources {:qns/cell {:adapter :state-cell :config {:init :ok}}}
             :provides {:qns/ns *ns* :qns/with (:with-resource r)}})")
        (let [ns-sym (ns-name ((:entrypoint-value app) :qns/ns))
              with-r ((:entrypoint-value app) :qns/with)
              entered (java.util.concurrent.CountDownLatch. 1)
              release (java.util.concurrent.CountDownLatch. 1)
              ns-during-lease (atom nil)
              lease-fut (future
                          (with-r (fn [_]
                                    (.countDown entered)
                                    (.await release 5 java.util.concurrent.TimeUnit/SECONDS)
                                    (reset! ns-during-lease (boolean (find-ns ns-sym))))))]
          (is (.await entered 2 java.util.concurrent.TimeUnit/SECONDS))
          (let [summary ((:close! app) {:drain-timeout-ms 80})]
            (is (= [0] (:quarantined summary)))
            (is (some? (find-ns ns-sym))
                "Generation namespace must stay loaded while quarantined lease is active")
            (.countDown release)
            @lease-fut
            (is (true? @ns-during-lease) "Running lease must observe live generation namespace")
            (loop [n 0]
              (when (and (< n 100) (find-ns ns-sym))
                (Thread/sleep 20)
                (recur (inc n))))
            (is (nil? (find-ns ns-sym))
                "Generation namespace must be reclaimed once quarantined lease settles")))
        (finally
          ((:close! app))))))

  (testing "AOT compile sets *file* across subsequent plugin forms and recovers cleanly after failure"
    (let [dir (.toFile (Files/createTempDirectory "cordis-aot-r2" (make-array java.nio.file.attribute.FileAttribute 0)))
          out-dir (io/file dir "classes")
          before-file *file*
          compile-plugin! (requiring-resolve 'cordis.aot-compile/compile-plugin!)]
      (try
        (.mkdirs out-dir)
        (let [good-file (io/file dir "good.clj")
              good2-file (io/file dir "good2.clj")]
          (spit good-file
                "(def seen-file *file*)\n{:provides {:good/file seen-file}}")
          (spit (io/file dir "bad.clj")
                "(throw (ex-info \"boom\" {}))\n{:provides {:bad/x 1}}")
          (spit good2-file
                "(def seen-file2 *file*)\n{:provides {:good2/file seen-file2}}")
          (let [resolve-file (requiring-resolve 'cordis.plugin-files/resolve-file)
                ns1 (compile-plugin! dir (.getAbsolutePath out-dir) "cordis/plugins/good")]
            (is (= (str (resolve-file [dir] "cordis/plugins/good"))
                   (str (deref (ns-resolve (symbol ns1) 'seen-file))))
                "Subsequent top-level form during AOT compile must see the real plugin file path"))
          (is (= before-file *file*))
          (is (thrown? Throwable (compile-plugin! dir (.getAbsolutePath out-dir) "cordis/plugins/bad")))
          (is (= before-file *file*))
          (let [resolve-file (requiring-resolve 'cordis.plugin-files/resolve-file)
                ns2 (compile-plugin! dir (.getAbsolutePath out-dir) "cordis/plugins/good2")]
            (is (= (str (resolve-file [dir] "cordis/plugins/good2"))
                   (str (deref (ns-resolve (symbol ns2) 'seen-file2))))
                "Subsequent compile after a failed compile must still see the real plugin file path"))
          (is (= before-file *file*)))
        (finally
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f))))))

  (testing "main/extract-store-path-arg takes last --store-path and run strips host --workspace with :workspace-root"
    (let [extract-store (requiring-resolve 'cordis.main/extract-store-path-arg)]
      (is (= "/second.db"
             (extract-store ["--store-path" "/first.db" "--store-path=/second.db"])))
      (is (= "/third.db"
             (extract-store ["--store-path=/first.db" "--store-path" "/third.db"]))))
    (let [dir (.toFile (Files/createTempDirectory "cordis-main-r2" (make-array java.nio.file.attribute.FileAttribute 0)))]
      (try
        (spit (io/file dir "echo_args.clj")
              "{:target :app/run :transform (fn [_] (fn [{:keys [args]}] args))}")
        (let [app (cordis/application {:plugin-path [dir]})]
          (try
            (is (= ["a" "--" "--workspace" "/downstream"]
                   (main/run app "cordis/plugins/echo_args"
                             ["--workspace" "/ignored" "a" "--" "--workspace" "/downstream"]
                             {:workspace-root (.getAbsolutePath dir)})))
            (finally ((:close! app)))))
        (finally
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f))))))

  (testing "Round 3: close! does not hang when an installer is blocked inside commit!"
    (let [app (cordis/application {:drain-timeout-ms 100})
          entered (java.util.concurrent.CountDownLatch. 1)
          release (java.util.concurrent.CountDownLatch. 1)
          attach-fut (future
                       (try
                         ((:attach! app)
                          {:install (fn [_]
                                      (.countDown entered)
                                      (.await release 5 java.util.concurrent.TimeUnit/SECONDS))})
                         :ok
                         (catch clojure.lang.ExceptionInfo e (:reason (ex-data e)))))]
      (try
        (is (.await entered 2 java.util.concurrent.TimeUnit/SECONDS))
        (let [close-fut (future ((:close! app) {:drain-timeout-ms 100}))
              summary (deref close-fut 1000 ::timed-out)]
          (is (not= ::timed-out summary)
              "close! must return its summary without waiting for the snapshot edit monitor")
          (is (map? summary)))
        (.countDown release)
        (is (= :app-closing (deref attach-fut 2000 ::attach-stuck)))
        (finally
          (.countDown release)
          ((:close! app))))))

  (testing "Round 3: partial-start rollback retains generation namespace until fault resolves"
    (let [captured-ns (atom nil)
          partial-adapter
          {:adapter-version 1
           :start (fn [{:keys [config]}]
                    (reset! captured-ns (:ns-sym config))
                    (throw (ex-info "partial boom"
                                    {:cordis/partial-allocation? true
                                     :cordis/partial-ctx {:check-ns (:check-ns config)}})))
           :stop (fn [{:keys [check-ns]} _]
                   (if (check-ns)
                     {:confirmed? true}
                     {:confirmed? false :error "gen-ns already removed"}))}
          app (cordis/application {:resource-adapters {:part partial-adapter}
                                   :drain-timeout-ms 150})]
      (try
        (is (thrown-with-msg?
              clojure.lang.ExceptionInfo #"partial boom"
              ((:define-plugin! app) "cordis/plugins/r3-partial-ns"
               "(let [ns-sym (ns-name *ns*)]
                  {:resources {:r3/p {:adapter :part
                                      :config {:ns-sym ns-sym
                                               :check-ns (fn [] (boolean (find-ns ns-sym)))}}}})")))
        (let [ns-sym @captured-ns
              fault-inst (:inst (first ((:faults app))))]
          (is (some? (find-ns ns-sym))
              "Generation namespace must stay alive while partial-start fault is unresolved")
          (is (true? (:resolved? ((:resolve-fault! app) fault-inst :adapter-confirmed)))
              "Adapter-confirmed retry must observe live generation namespace")
          (is (nil? (find-ns ns-sym))
              "Generation namespace must be reclaimed once partial-start fault resolves"))
        (finally
          ((:close! app))))))

  (testing "Round 3: plugin-checkpoint preserves captured state and respects :generation-budget 1"
    (let [app (cordis/application {:generation-budget 1})
          id "cordis/plugins/r3-ckpt-state"]
      (try
        ((:define-plugin! app) id
         "(let [a (atom 0)] {:provides {:r3/a a}})")
        (reset! ((:entrypoint-value app) :r3/a) 9)
        (let [restore! ((:plugin-checkpoint app) id)]
          ((:detach-plugin! app) id)
          (restore!)
          (is (= 9 @((:entrypoint-value app) :r3/a))
              "Checkpoint restore after full detach must preserve captured state without re-evaluating"))
        (finally
          ((:close! app)))))
    ;; Surplus placement reconciliation: checkpoint 1 placement, add 2nd identical placement, restore -> exactly 1
    (let [app (cordis/application)
          id "cordis/plugins/r3-ckpt-surplus"]
      (try
        ((:register-entrypoint app) :r3/x 10)
        ((:define-plugin! app) id "{:target :r3/x :transform #(+ % 3)}")
        (is (= 13 ((:entrypoint-value app) :r3/x)))
        (let [restore! ((:plugin-checkpoint app) id)
              desc ((:load-plugin app) id)]
          ((:attach! app) desc)
          (is (= 16 ((:entrypoint-value app) :r3/x)))
          (restore!)
          (is (= 13 ((:entrypoint-value app) :r3/x))
              "Checkpoint restore must detach surplus identical placements"))
        (finally
          ((:close! app))))))

  (testing "Round 3: failed edits release gen-ns-refs and cross-app reattach preserves gen-ns"
    (let [refs @(requiring-resolve 'cordis/gen-ns-refs)
          dir (.toFile (Files/createTempDirectory "cordis-r3-reattach" (make-array java.nio.file.attribute.FileAttribute 0)))]
      (try
        (spit (io/file dir "shared2.clj")
              "(let [ns-sym (ns-name *ns*)] {:provides {:sh2/check (fn [] (boolean (find-ns ns-sym))) :sh2/ns ns-sym}})")
        (let [app-a (cordis/application {:plugin-path [dir]})
              app-b (cordis/application)]
          (try
            ;; Failed definition must not leak gen-ns-refs
            (let [before-keys (set (keys @@(requiring-resolve 'cordis/gen-ns-refs)))]
              (is (thrown? clojure.lang.ExceptionInfo
                           ((:define-plugin! app-a) "cordis/plugins/r3-bad-def"
                            "{:target :nonexistent/ep :transform identity}")))
              (is (= before-keys (set (keys @@(requiring-resolve 'cordis/gen-ns-refs))))
                  "Failed define-plugin! must not leak gen-ns-refs"))
            ;; Cross-app attach -> detach -> reattach -> close origin -> still alive in app-b
            (let [desc ((:load-plugin app-a) "cordis/plugins/shared2")
                  ns-sym (:cordis/gen-ns (meta desc))
                  h1 ((:attach! app-b) desc)]
              ((:detach! app-b) h1)
              ((:attach! app-b) desc)
              ((:close! app-a))
              (is (true? (((:entrypoint-value app-b) :sh2/check)))
                  "Reattached exported descriptor must keep gen-ns alive after origin closes")
              ((:close! app-b))
              (is (nil? (find-ns ns-sym))))
            ;; Failed cross-app attach must not pin origin's ns after origin closes
            (let [app-c (cordis/application {:plugin-path [dir]})
                  app-d (cordis/application)]
              (try
                (let [desc ((:load-plugin app-c) "cordis/plugins/shared2")
                      ns-sym (:cordis/gen-ns (meta desc))]
                  ((:register-entrypoint app-d) :sh2/check :existing)
                  (is (thrown? clojure.lang.ExceptionInfo ((:attach! app-d) desc)))
                  ((:close! app-c))
                  (is (nil? (find-ns ns-sym))
                      "Failed cross-app attach must not keep origin gen-ns pinned")
                  ;; Attaching an expired descriptor after origin closed must reject with :expired-descriptor
                  (let [app-e (cordis/application)]
                    (try
                      (is (= :expired-descriptor
                             (try ((:attach! app-e) desc)
                                  nil
                                  (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))))
                      (finally ((:close! app-e))))))
                (finally
                  ((:close! app-c))
                  ((:close! app-d)))))
            (finally
              ((:close! app-a))
              ((:close! app-b)))))
        (finally
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f)))))
    (let [stop-entered (java.util.concurrent.CountDownLatch. 1)
          stop-release (java.util.concurrent.CountDownLatch. 1)
          stop-seen-ns (atom nil)
          calls (atom 0)
          slow-stop-adapter
          {:adapter-version 1
           :start (fn [{:keys [config]}] {:handle :h :ns-sym (:ns-sym config)})
           :stop (fn [{:keys [ns-sym]} _]
                   (let [n (swap! calls inc)]
                     (if (= 1 n)
                       (do
                         (.countDown stop-entered)
                         (loop []
                           (when-not (try (.await stop-release 5 java.util.concurrent.TimeUnit/SECONDS)
                                          (catch InterruptedException _ false))
                             (recur)))
                         (reset! stop-seen-ns (boolean (find-ns ns-sym)))
                         {:confirmed? true})
                       {:confirmed? true})))}
          app (cordis/application {:resource-adapters {:slowstop slow-stop-adapter}
                                   :drain-timeout-ms 50})]
      (try
        ((:define-plugin! app) "cordis/plugins/r3-slow-stop"
         "(let [ns-sym (ns-name *ns*)]
            {:resources {:r3/ss {:adapter :slowstop :drain-timeout-ms 50 :config {:ns-sym ns-sym}}}
             :provides {:r3/ss-ns ns-sym}})")
        (let [ns-sym ((:entrypoint-value app) :r3/ss-ns)]
          ((:detach-plugin! app) "cordis/plugins/r3-slow-stop")
          (is (.await stop-entered 2 java.util.concurrent.TimeUnit/SECONDS))
          ;; Wait for stop timeout to record :stop-unknown fault
          (loop [n 0]
            (when (and (< n 150) (empty? ((:faults app))))
              (Thread/sleep 20)
              (recur (inc n))))
          (let [fault-inst (:inst (first ((:faults app))))]
            (is (some? fault-inst))
            ;; Retry resolves fault while original timed-out stop task is still running
            (is (true? (:resolved? ((:resolve-fault! app) fault-inst :adapter-confirmed))))
            (is (some? (find-ns ns-sym))
                "Generation namespace must stay alive while timed-out stop task is still running")
            (.countDown stop-release)
            (loop [n 0]
              (when (and (< n 100) (find-ns ns-sym))
                (Thread/sleep 20)
                (recur (inc n))))
            (is (true? @stop-seen-ns))
            (is (nil? (find-ns ns-sym))
                "Generation namespace must be reclaimed once timed-out stop task exits")))
        (finally
          (.countDown stop-release)
          ((:close! app))))))

  (testing "Round 3: cross-app exported descriptor and force-destroy live callback preserve gen-ns"
    (let [dir (.toFile (Files/createTempDirectory "cordis-r3-cross" (make-array java.nio.file.attribute.FileAttribute 0)))]
      (try
        (spit (io/file dir "shared.clj")
              "(let [ns-sym (ns-name *ns*)] {:provides {:shared/check (fn [] (boolean (find-ns ns-sym))) :shared/ns ns-sym}})")
        (let [app-a (cordis/application {:plugin-path [dir]})
              app-b (cordis/application)]
          (try
            (let [desc ((:load-plugin app-a) "cordis/plugins/shared")
                  ns-sym (:cordis/gen-ns (meta desc))]
              ((:attach! app-b) desc)
              ((:close! app-a))
              (is (true? (((:entrypoint-value app-b) :shared/check)))
                  "Closing originating app must keep shared exported descriptor namespace alive for other app")
              ((:close! app-b))
              (is (nil? (find-ns ns-sym))
                  "Shared exported descriptor namespace must be reclaimed once all using apps close"))
            (finally
              ((:close! app-a))
              ((:close! app-b)))))
        (finally
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f)))))
    (let [app (cordis/application {:drain-timeout-ms 60})]
      (try
        ((:define-plugin! app) "cordis/plugins/r3-fd-ns"
         "(let [r (cordis/current-resource :fd/cell)
                ns-sym (ns-name *ns*)]
            {:resources {:fd/cell {:adapter :state-cell :timeout-policy :force-destroy :config {:init 1}}}
             :provides {:fd/ns ns-sym :fd/with (:with-resource r)}})")
        (let [ns-sym ((:entrypoint-value app) :fd/ns)
              with-r ((:entrypoint-value app) :fd/with)
              entered (java.util.concurrent.CountDownLatch. 1)
              release (java.util.concurrent.CountDownLatch. 1)
              seen-ns (atom nil)
              lease-fut (future
                          (with-r (fn [_]
                                    (.countDown entered)
                                    (.await release 5 java.util.concurrent.TimeUnit/SECONDS)
                                    (reset! seen-ns (boolean (find-ns ns-sym))))))]
          (is (.await entered 2 java.util.concurrent.TimeUnit/SECONDS))
          (let [summary ((:close! app) {:drain-timeout-ms 60})]
            (is (= [0] (:closed summary)))
            (is (some? (find-ns ns-sym))
                "Generation namespace must stay alive across force-destroy while callback lease is active")
            (.countDown release)
            @lease-fut
            (is (true? @seen-ns))
            (loop [n 0]
              (when (and (< n 100) (find-ns ns-sym))
                (Thread/sleep 20)
                (recur (inc n))))
            (is (nil? (find-ns ns-sym))
                "Generation namespace must be reclaimed once force-destroyed callback finishes")))
        (finally
          ((:close! app))))))

  (testing "Round 3: secrets plugin rejects world-writable parent directory on POSIX"
    (let [dir (.toFile (Files/createTempDirectory "cordis-sec-r3" (make-array java.nio.file.attribute.FileAttribute 0)))
          test-dir (.getParentFile (io/file (io/resource "cordis_test.clj")))
          shipped-plugins (io/file test-dir "../plugins")
          app (cordis/application {:plugin-path [shipped-plugins]})]
      (try
        ((:register-plugin! app) "cordis/plugins/secrets")
        (let [store ((:entrypoint-value app) :secrets/store)
              enc-file (io/file dir "secrets.enc")]
          (when (.contains (.supportedFileAttributeViews (.getFileSystem (.toPath dir))) "posix")
            (Files/setPosixFilePermissions (.toPath dir)
                                           (java.nio.file.attribute.PosixFilePermissions/fromString "rwxrwxrwx"))
            (let [err (try ((:put! store) "k" "v" {:file (str enc-file)})
                           nil
                           (catch clojure.lang.ExceptionInfo e (ex-data e)))]
              (is (= :insecure-keyfile (:reason err))
                  "World-writable parent directory must be rejected for keyfile creation"))))
        (finally
          ((:close! app))
          (when (.contains (.supportedFileAttributeViews (.getFileSystem (.toPath dir))) "posix")
            (try (Files/setPosixFilePermissions (.toPath dir)
                                                (java.nio.file.attribute.PosixFilePermissions/fromString "rwx------"))
                 (catch Exception _)))
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f)))))))

(def ^:dynamic *checkpoint-install-calls* nil)
(def ^:dynamic *aot-side-effect-count* nil)

(deftest round2-host-hardening-and-simplification-regressions
  (testing "Reload-orphan GC reclaims obsolete program labels even when fiber count is unchanged"
    (let [reg-initial @(requiring-resolve 'cordis.registry/initial)
          reg-attach (requiring-resolve 'cordis.registry/attach)
          reg-reload (requiring-resolve 'cordis.registry/reload-attachments)
          reg-file-plugin (requiring-resolve 'cordis.registry/file-plugin)
          id "cordis/plugins/r2-gc-reload"
          s1 (reg-attach reg-initial (reg-file-plugin id {:provides {:r2/v 1}}) (Object.) {})
          s2 (reg-reload s1 id (reg-file-plugin id {:provides {:r2/v 2}}))]
      (is (= 1 (count (:fibers (:cut s2)))))
      (is (= 1 (count (:program s2)))
          "Obsolete stage label from reloaded provider must be reclaimed by gc-stages")))

  (testing "aot_compile split-last-form handles ::alias/key, #::alias maps, discards, and side-effecting prefixes"
    (let [split-fn @(requiring-resolve 'cordis.aot-compile/split-last-form)
          src "(require '[clojure.string :as my-str])\n(def k ::my-str/foo)\n(def m #::my-str{:a 1 :b `(~@[:x])})\n#_[:ignored :form]\n{:provides {:aot/k [k m]}} ; trailing comment\n#_trailing-discard"
          [pre last-form trailing] (split-fn src)]
      (is (= "{:provides {:aot/k [k m]}}" last-form))
      (is (clojure.string/includes? pre "::my-str/foo"))
      (is (clojure.string/includes? trailing "#_trailing-discard")))
    (let [dir (.toFile (Files/createTempDirectory "cordis-aot-r2" (make-array java.nio.file.attribute.FileAttribute 0)))
          out-dir (io/file dir "classes")
          compile-plugin! (requiring-resolve 'cordis.aot-compile/compile-plugin!)]
      (try
        (.mkdirs out-dir)
        (spit (io/file dir "alias_test.clj")
              "(require '[clojure.string :as my-s])\n{:provides {:aot/alias-kw ::my-s/ok}}")
        (let [ns-str (compile-plugin! (str dir) (str out-dir) "alias_test")]
          (is (clojure.string/starts-with? ns-str "cordis.aot.p")))
        (finally
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f))))))

  (testing "fs/with-locked-file rejects symlink at <path>.lock"
    (let [dir (.toFile (Files/createTempDirectory "cordis-lock-r2" (make-array java.nio.file.attribute.FileAttribute 0)))
          target (.toPath (io/file dir "data.edn"))
          victim (.toPath (io/file dir "victim.txt"))
          lock-path (.toPath (io/file dir "data.edn.lock"))
          with-locked-file (requiring-resolve 'cordis.fs/with-locked-file)]
      (try
        (spit (.toFile victim) "untouched")
        (when-not (cordis.fs/windows-os?)
          (Files/createSymbolicLink lock-path victim (make-array java.nio.file.attribute.FileAttribute 0))
          (let [err (try (with-locked-file target (fn [] :should-not-run))
                         nil
                         (catch clojure.lang.ExceptionInfo e (ex-data e)))]
            (is (= :forbidden (:reason err))
                "Symlink lock file must be rejected with :forbidden")))
        (finally
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f))))))

  (testing "secrets.clj rejects leaf symlink, oversized keyfile, and missing key on existing store"
    (let [dir (.toFile (Files/createTempDirectory "cordis-sec-r2" (make-array java.nio.file.attribute.FileAttribute 0)))
          test-dir (.getParentFile (io/file (io/resource "cordis_test.clj")))
          shipped-plugins (io/file test-dir "../plugins")
          app (cordis/application {:plugin-path [shipped-plugins]})]
      (try
        ((:register-plugin! app) "cordis/plugins/secrets")
        (let [store ((:entrypoint-value app) :secrets/store)]
          ;; 1. Leaf symlink on secrets.enc must be rejected (not resolved away)
          (when-not (cordis.fs/windows-os?)
            (let [real-file (io/file dir "real.enc")
                  link-file (io/file dir "link.enc")]
              (spit real-file "{}")
              (Files/createSymbolicLink (.toPath link-file) (.toPath real-file)
                                        (make-array java.nio.file.attribute.FileAttribute 0))
              (let [err (try ((:get store) "k" {:file (str link-file)})
                             nil
                             (catch clojure.lang.ExceptionInfo e (ex-data e)))]
                (is (= :insecure-secrets (:reason err))
                    "Leaf symlink secrets.enc must be rejected"))))
          ;; 2. Oversized keyfile (> 4 KiB) must be rejected while reading (isolate CORDIS_SECRETS_KEY)
          (let [enc-big (io/file dir "big.enc")
                key-big (io/file dir "big.enc.key")]
            (spit enc-big "{\"v\":1,\"alg\":\"AES-256-GCM\",\"iv\":\"AAAA\",\"ct\":\"AAAA\"}")
            (spit key-big (apply str (repeat 5000 "A")))
            (when (.contains (.supportedFileAttributeViews (.getFileSystem (.toPath key-big))) "posix")
              (Files/setPosixFilePermissions (.toPath key-big)
                                             (java.nio.file.attribute.PosixFilePermissions/fromString "rw-------")))
            (let [err (try ((:get store) "k" {:file (str enc-big) :master-key false})
                           nil
                           (catch clojure.lang.ExceptionInfo e (ex-data e)))]
              (is (= :insecure-keyfile (:reason err))
                  "Oversized keyfile must fail closed with :insecure-keyfile")))
          ;; 3. Existing secrets.enc with deleted keyfile must fail with :missing-key on put! (not overwrite key)
          (let [enc-mk (io/file dir "mk.enc")
                key-mk (io/file dir "mk.enc.key")]
            ((:put! store) "a" "1" {:file (str enc-mk) :master-key false})
            (is (.exists key-mk))
            (.delete key-mk)
            (let [err (try ((:put! store) "b" "2" {:file (str enc-mk) :master-key false})
                           nil
                           (catch clojure.lang.ExceptionInfo e (ex-data e)))]
              (is (= :missing-key (:reason err))
                  "put! on existing ciphertext without key must throw :missing-key")
              (is (not (.exists key-mk))
                  "put! must not synthesize a replacement keyfile for an existing store")))
          ;; 4. :delete! on missing store returns false and creates neither store nor keyfile
          (let [enc-del (io/file dir "missing.enc")
                key-del (io/file dir "missing.enc.key")]
            (is (false? ((:delete! store) "nope" {:file (str enc-del) :master-key false})))
            (is (not (.exists enc-del)))
            (is (not (.exists key-del))))
          ;; 5. Malformed UTF-8 bytes in secrets.enc are rejected strictly
          (let [enc-bad (io/file dir "badutf8.enc")
                raw-key (byte-array 32)]
            (Files/write (.toPath enc-bad) (byte-array [(unchecked-byte 0xFF) (unchecked-byte 0xFE)])
                         (make-array java.nio.file.OpenOption 0))
            (is (thrown? clojure.lang.ExceptionInfo
                  ((:get store) "k" {:file (str enc-bad) :master-key raw-key}))
                "Malformed UTF-8 bytes in secrets store must be rejected"))
          ;; 6. Symlinked CORDIS_SETTINGS_FILE places fallback secrets beside canonical settings file,
          ;;    and .. past a symlinked parent resolves parent before collapsing ..
          (when-not (cordis.fs/windows-os?)
            (let [real-dir (io/file dir "real-cfg")
                  link-dir (io/file dir "link-cfg")
                  _ (.mkdirs real-dir)
                  _ (.mkdirs link-dir)
                  real-settings (io/file real-dir "settings.edn")
                  link-settings (io/file link-dir "settings-link.edn")]
              (spit real-settings "{}")
              (Files/createSymbolicLink (.toPath link-settings) (.toPath real-settings)
                                        (make-array java.nio.file.attribute.FileAttribute 0))
              (is (= (.toPath (io/file (.getCanonicalFile real-dir) "secrets.enc"))
                     ((:resolve-path store) {:settings-file (str link-settings)}))
                  "Symlinked settings file must resolve fallback secrets beside canonical settings file")
              ;; .. past symlinked parent directory
              (let [deep-real (io/file real-dir "nested" "sub")
                    _ (.mkdirs deep-real)
                    dir-link (.toPath (io/file link-dir "to-sub"))]
                (Files/createSymbolicLink dir-link (.toPath deep-real)
                                          (make-array java.nio.file.attribute.FileAttribute 0))
                (is (= (.toPath (io/file (.getCanonicalFile (io/file real-dir "nested")) "leaf.enc"))
                       (cordis.fs/resolve-with-real-ancestor (.resolve (.resolve dir-link "..") "leaf.enc") true))
                    "resolve-with-real-ancestor preserve-leaf? must resolve symlinked parent before collapsing .."))))
          ;; 7. World-writable non-sticky grandparent rejects writes (without creating subdirs) even with configured :master-key
          (when (.contains (.supportedFileAttributeViews (.getFileSystem (.toPath dir))) "posix")
            (let [unsafe-grand (io/file dir "unsafe-777")
                  priv-sub (io/file unsafe-grand "priv-sub")
                  missing-sub (io/file unsafe-grand "should-not-create")
                  _ (.mkdirs priv-sub)
                  _ (Files/setPosixFilePermissions (.toPath priv-sub)
                                                   (java.nio.file.attribute.PosixFilePermissions/fromString "rwx------"))
                  _ (Files/setPosixFilePermissions (.toPath unsafe-grand)
                                                   (java.nio.file.attribute.PosixFilePermissions/fromString "rwxrwxrwx"))
                  raw-key (byte-array 32)]
              (try
                (is (thrown? clojure.lang.ExceptionInfo
                      ((:put! store) "k" "v" {:file (str (io/file priv-sub "s.enc")) :master-key raw-key}))
                    "Writable non-sticky ancestor must be rejected even with configured :master-key")
                (is (thrown? clojure.lang.ExceptionInfo
                      ((:put! store) "k" "v" {:file (str (io/file missing-sub "s.enc")) :master-key raw-key})))
                (is (not (.exists missing-sub))
                    "resolve-verified-parent! must not create subdirectories under an unsafe ancestor")
                ;; Symlink inside unsafe lexical ancestor pointing to a safe dir must STILL be rejected!
                (let [safe-dest (io/file dir "safe-dest")
                      _ (.mkdirs safe-dest)
                      _ (Files/setPosixFilePermissions (.toPath safe-dest)
                                                       (java.nio.file.attribute.PosixFilePermissions/fromString "rwx------"))
                      sym-in-unsafe (.toPath (io/file unsafe-grand "to-safe"))]
                  (Files/createSymbolicLink sym-in-unsafe (.toPath safe-dest)
                                            (make-array java.nio.file.attribute.FileAttribute 0))
                  (is (thrown? clojure.lang.ExceptionInfo
                        ((:get store) "k" {:file (str (.resolve sym-in-unsafe "s.enc")) :master-key raw-key}))
                      "Read through symlink inside unsafe lexical ancestor must be rejected")
                  (is (thrown? clojure.lang.ExceptionInfo
                        ((:put! store) "k" "v" {:file (str (.resolve sym-in-unsafe "s.enc")) :master-key raw-key}))
                      "Write through symlink inside unsafe lexical ancestor must be rejected")
                  ;; Multi-hop symlink: safe-hop -> unsafe-grand/to-safe -> safe-dest must reject intermediate unsafe-grand!
                  (let [safe-hop-dir (io/file dir "safe-hop-dir")
                        _ (.mkdirs safe-hop-dir)
                        _ (Files/setPosixFilePermissions (.toPath safe-hop-dir)
                                                         (java.nio.file.attribute.PosixFilePermissions/fromString "rwx------"))
                        hop1 (.toPath (io/file safe-hop-dir "hop1"))]
                    (Files/createSymbolicLink hop1 sym-in-unsafe
                                              (make-array java.nio.file.attribute.FileAttribute 0))
                    (is (thrown? clojure.lang.ExceptionInfo
                          (cordis.fs/verify-existing-parent-chain! (.resolve hop1 "s.enc")))
                        "Multi-hop symlink traversing unsafe intermediate directory must be rejected")
                    (is (thrown? clojure.lang.ExceptionInfo
                          (cordis.fs/resolve-verified-parent! (.resolve hop1 "s.enc")))
                        "resolve-verified-parent! must validate every intermediate symlink hop")
                    ;; Settings leaf symlink traversing unsafe intermediate dir: safe-hop/slink.edn -> unsafe-grand/hop.edn -> safe-dest/settings.edn
                    (let [real-settings (io/file safe-dest "settings.edn")
                          _ (spit real-settings "{}")
                          mid-settings-link (.toPath (io/file unsafe-grand "hop-settings.edn"))
                          outer-settings-link (.toPath (io/file safe-hop-dir "outer-settings.edn"))]
                      (Files/createSymbolicLink mid-settings-link (.toPath real-settings)
                                                (make-array java.nio.file.attribute.FileAttribute 0))
                      (Files/createSymbolicLink outer-settings-link mid-settings-link
                                                (make-array java.nio.file.attribute.FileAttribute 0))
                      (is (thrown? clojure.lang.ExceptionInfo
                            ((:get store) "k" {:settings-file (str outer-settings-link) :master-key raw-key}))
                          "Settings leaf symlink traversing unsafe intermediate dir must be rejected on read")
                      (is (thrown? clojure.lang.ExceptionInfo
                            ((:put! store) "k" "v" {:settings-file (str outer-settings-link) :master-key raw-key}))
                          "Settings leaf symlink traversing unsafe intermediate dir must be rejected on write")
                      ;; Dangling settings leaf symlink: :resolve-path, workspace protection, and put!/get MUST agree on the link parent!
                      (let [dang-link-dir (io/file dir "dang-link-dir")
                            dang-target-dir (io/file dir "dang-target-dir")
                            _ (.mkdirs dang-link-dir)
                            _ (.mkdirs dang-target-dir)
                            _ (Files/setPosixFilePermissions (.toPath dang-link-dir)
                                                             (java.nio.file.attribute.PosixFilePermissions/fromString "rwx------"))
                            _ (Files/setPosixFilePermissions (.toPath dang-target-dir)
                                                             (java.nio.file.attribute.PosixFilePermissions/fromString "rwx------"))
                            dang-link (.toPath (io/file dang-link-dir "dangling-settings.edn"))
                            missing-target (.toPath (io/file dang-target-dir "missing-settings.edn"))
                            _ (Files/createSymbolicLink dang-link missing-target
                                                        (make-array java.nio.file.attribute.FileAttribute 0))
                            resolved-p ((:resolve-path store) {:settings-file (str dang-link)})
                            protected (workspace/protected-paths-from-env {"CORDIS_SETTINGS_FILE" (str dang-link)} {})
                            protected-sec (some #(when (= "default secrets store" (:label %)) (:path %)) protected)
                            expected-p (.toPath (io/file (.getCanonicalFile dang-link-dir) "secrets.enc"))]
                        (is (= expected-p resolved-p))
                        (is (= (str expected-p) (str protected-sec)))
                        ((:put! store) "dk" "dv" {:settings-file (str dang-link) :master-key false})
                        (is (.exists (.toFile expected-p))
                            "Dangling settings symlink must write secrets.enc beside link parent matching :resolve-path and workspace protection")
                        (is (not (.exists (io/file dang-target-dir "secrets.enc")))
                            "Dangling settings symlink must NOT write secrets.enc into unprotected target dir")
                        (is (= "dv" ((:get store) "dk" {:settings-file (str dang-link) :master-key false})))
                        ;; Dangling settings leaf symlink through unsafe intermediate dir MUST still be rejected!
                        (let [bad-dang (.toPath (io/file dang-link-dir "bad-dangling.edn"))]
                          (Files/createSymbolicLink bad-dang (.toPath (io/file unsafe-grand "no-such.edn"))
                                                    (make-array java.nio.file.attribute.FileAttribute 0))
                          (is (thrown? clojure.lang.ExceptionInfo
                                ((:put! store) "dk" "dv" {:settings-file (str bad-dang) :master-key raw-key}))
                              "Dangling settings symlink targeting unsafe directory must still be rejected")))))
                  ;; Alias swap while waiting for lock in mutate-secrets! must retry on new target rather than overwriting old store A with B's data
                  (let [dir-a (io/file dir "swap-a")
                        dir-b (io/file dir "swap-b")
                        _ (.mkdirs dir-a)
                        _ (.mkdirs dir-b)
                        _ (Files/setPosixFilePermissions (.toPath dir-a)
                                                         (java.nio.file.attribute.PosixFilePermissions/fromString "rwx------"))
                        _ (Files/setPosixFilePermissions (.toPath dir-b)
                                                         (java.nio.file.attribute.PosixFilePermissions/fromString "rwx------"))
                        alias-dir (.toPath (io/file dir "swap-alias"))
                        _ (Files/createSymbolicLink alias-dir (.toPath dir-a)
                                                    (make-array java.nio.file.attribute.FileAttribute 0))
                        alias-file (str (.resolve alias-dir "s.enc"))]
                    ((:put! store) "keep-a" "va" {:file (str (io/file dir-a "s.enc")) :master-key raw-key})
                    ((:put! store) "keep-b" "vb" {:file (str (io/file dir-b "s.enc")) :master-key raw-key})
                    ;; Simulate alias switching from dir-a -> dir-b right when with-locked-file acquires the lock on dir-a
                    (let [orig-lock cordis.fs/with-locked-file
                          swapped? (atom false)]
                      (with-redefs [cordis.fs/with-locked-file
                                    (fn [p f]
                                      (orig-lock p (fn []
                                                     (when (compare-and-set! swapped? false true)
                                                       (Files/delete alias-dir)
                                                       (Files/createSymbolicLink alias-dir (.toPath dir-b)
                                                                                 (make-array java.nio.file.attribute.FileAttribute 0)))
                                                     (f))))]
                        ((:put! store) "new-k" "nv" {:file alias-file :master-key raw-key})))
                    ;; Store A MUST retain its original value and NOT be overwritten with Store B!
                    (is (= "va" ((:get store) "keep-a" {:file (str (io/file dir-a "s.enc")) :master-key raw-key})))
                    (is (nil? ((:get store) "keep-b" {:file (str (io/file dir-a "s.enc")) :master-key raw-key})))
                    ;; Store B MUST have both its original key and the new key!
                    (is (= "vb" ((:get store) "keep-b" {:file (str (io/file dir-b "s.enc")) :master-key raw-key})))
                    (is (= "nv" ((:get store) "new-k" {:file (str (io/file dir-b "s.enc")) :master-key raw-key})))))
                (finally
                  (Files/setPosixFilePermissions (.toPath unsafe-grand)
                                                 (java.nio.file.attribute.PosixFilePermissions/fromString "rwx------"))))))
          ;; 8. Inaccessible parent directory raises an I/O error instead of silently returning nil/empty
          (when (.contains (.supportedFileAttributeViews (.getFileSystem (.toPath dir))) "posix")
            (let [no-access (io/file dir "chmod-000")
                  inner (io/file no-access "sub")
                  _ (.mkdirs inner)
                  _ (Files/setPosixFilePermissions (.toPath no-access)
                                                   (java.nio.file.attribute.PosixFilePermissions/fromString "---------"))]
              (try
                ;; Only assert when the OS actually denies search access (root/privileged processes bypass chmod 000)
                (when (try (Files/readAttributes (.toPath inner) java.nio.file.attribute.BasicFileAttributes
                                                 (into-array java.nio.file.LinkOption [java.nio.file.LinkOption/NOFOLLOW_LINKS]))
                           false
                           (catch java.nio.file.AccessDeniedException _ true))
                  (is (thrown? clojure.lang.ExceptionInfo
                        ((:get store) "k" {:file (str (io/file inner "s.enc")) :master-key false}))
                      "Inaccessible parent directory must raise an error, not return nil")
                  (is (thrown? clojure.lang.ExceptionInfo
                        ((:list-keys store) {:file (str (io/file inner "s.enc")) :master-key false}))
                      "Inaccessible parent directory must raise an error on :list-keys, not return []"))
                (finally
                  (Files/setPosixFilePermissions (.toPath no-access)
                                                 (java.nio.file.attribute.PosixFilePermissions/fromString "rwx------"))))))
          ;; 9. Workspace protection preserves raw CORDIS_SETTINGS_FILE with leading space (matching secrets opener)
          (let [sp-dir (io/file dir " leading-space")
                _ (.mkdirs sp-dir)
                sp-settings (str " leading-space" java.io.File/separator "settings.edn")
                protected (workspace/protected-paths-from-env {"CORDIS_SETTINGS_FILE" sp-settings} {})
                protected-secrets (some #(when (= "default secrets store" (:label %)) (:path %)) protected)
                expected-secrets (str " leading-space" java.io.File/separator "secrets.enc")]
            (is (clojure.string/ends-with? (str protected-secrets) expected-secrets)
                "Workspace protection must preserve leading spaces in CORDIS_SETTINGS_FILE matching secrets opener")))
        (finally
          ((:close! app))
          (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f))))))

  (testing "workspace/normalize-rel-path rejects lone/reversed/truncated surrogates and preserves valid pairs"
    (is (= "note-\uD83D\uDE00.txt" (workspace/normalize-rel-path "note-\uD83D\uDE00.txt")))
    (is (false? (workspace/valid-rel-path? (str "bad-" (char 0xD800) ".txt"))))
    (is (false? (workspace/valid-rel-path? (str "bad-" (char 0xDC00) ".txt"))))
    (is (false? (workspace/valid-rel-path? (str "bad-" (char 0xDC00) (char 0xD800) ".txt"))))
    (is (false? (workspace/valid-rel-path? (str "trailing-" (char 0xD800))))))

  (testing "cordis.main/extract-store-path-arg honors server grammar, preserves raw path, rejects malformed values, and scopes by runner"
    (let [extract-store (requiring-resolve 'cordis.main/extract-store-path-arg)]
      (is (= "/var/db.sqlite3" (extract-store ["cordis/plugins/llm/server" "--" "--store-path" "/var/db.sqlite3"])))
      (is (nil? (extract-store ["--allowed-host" "--store-path" "/not-a-store.db"]))
          "Value of --allowed-host must not be misparsed as a --store-path flag")
      (is (= " /raw spaces/db.sqlite3 "
             (extract-store ["--store-path" " /raw spaces/db.sqlite3 "]))
          "Raw non-blank store path text must be preserved without trimming")
      (is (thrown? clojure.lang.ExceptionInfo
            (extract-store ["--store-path" "/first.sqlite3" "--store-path"]))
          "Missing --store-path value must be rejected")
      (is (thrown? clojure.lang.ExceptionInfo
            (extract-store ["--store-path=/first.sqlite3" "--store-path=   "]))
          "Blank --store-path= value must be rejected")
      (is (nil? (extract-store "cordis/plugins/echo_args" ["--store-path" "/unrelated.db"]))
          "Unrelated startup plugin must not override store path")
      (is (nil? (extract-store "cordis/plugins/startup" ["cordis/plugins/echo_args" "--" "--store-path" "/unrelated.db"]))
          "Unrelated runner under startup must not override store path")
      (is (nil? (extract-store "cordis/plugins/startup"
                               ["cordis/plugins/echo_args" "--plugins-file" "m.txt" "--" "--store-path" "/unrelated.db"]))
          "Explicit unrelated plugin takes precedence over --plugins-file in startup.clj")
      (is (= "/boot.db"
             (extract-store "cordis/plugins/llm/server-bootstrap" ["--rodeo" "--manifest" "m.txt" "--store-path" "/boot.db"])))
      (is (nil? (extract-store "cordis/plugins/llm/server-bootstrap" ["--manifest" "--store-path" "/boot.db"]))
          "Bootstrap --manifest consumes --store-path as its path value")
      ;; Bootstrap selected THROUGH startup must also strip bootstrap args, UNLESS server-owner comes AFTER bootstrap
      (is (= "/boot-via-startup.db"
             (extract-store "cordis/plugins/startup"
                            ["cordis/plugins/llm/server-bootstrap" "--" "--rodeo" "--manifest" "m.txt" "--store-path" "/boot-via-startup.db"])))
      (is (nil? (extract-store "cordis/plugins/startup"
                               ["cordis/plugins/llm/server-bootstrap" "--" "--manifest" "--store-path" "/ignored.db"])))
      (let [full-owner-deps ["cordis/plugins/settings"
                             "cordis/plugins/llm/libraries" "cordis/plugins/llm/common"
                             "cordis/plugins/llm/sqlite" "cordis/plugins/llm/events"
                             "cordis/plugins/llm/threads" "cordis/plugins/llm/runs"
                             "cordis/plugins/llm/attachments" "cordis/plugins/llm/server"
                             "cordis/plugins/llm/http-server"]
            live-plugins (conj full-owner-deps "cordis/plugins/llm/server-bootstrap" "cordis/plugins/llm/server-owner")
            dormant-plugins (vec (remove #{"cordis/plugins/settings"} live-plugins))]
        (is (= "state.db"
               (extract-store "cordis/plugins/startup"
                              (into live-plugins ["--" "--allowed-host" "--rodeo" "--store-path" "state.db"])))
            "When live server-owner is registered after server-bootstrap, server-owner owns :app/run and --rodeo is NOT stripped")
        (is (= "state.db"
               (extract-store "cordis/plugins/startup"
                              (into dormant-plugins ["--" "--manifest" "--host" "--store-path" "state.db"])))
            "When server-owner after server-bootstrap is dormant (missing settings), bootstrap remains :app/run and consumes --manifest --host"))
      (is (= "state.db"
             (extract-store "cordis/plugins/startup"
                            ["cordis/plugins/llm/server-bootstrap" "cordis/plugins/llm/server-owner"
                             "--" "--manifest" "--host" "--store-path" "state.db"]))
          "When server-owner after server-bootstrap is dormant (missing requirements), bootstrap remains :app/run and consumes --manifest --host")
      ;; --plugins-file inspects actual file contents rather than blindly assuming a server
      (let [pf-dir (.toFile (Files/createTempDirectory "cordis-pf-r2" (make-array java.nio.file.attribute.FileAttribute 0)))
            unrelated-pf (io/file pf-dir "unrelated.txt")
            server-pf (io/file pf-dir "server.txt")]
        (try
          (spit unrelated-pf "cordis/plugins/echo_args\n")
          (spit server-pf "cordis/plugins/llm/server-owner\n")
          (is (nil? (extract-store "cordis/plugins/startup"
                                   ["--plugins-file" (.getAbsolutePath unrelated-pf) "--" "--store-path" "/unrelated.db"]))
              "--plugins-file listing only unrelated plugins must not override store path")
          (is (= "/srv.db"
                 (extract-store "cordis/plugins/startup"
                                ["--plugins-file" (.getAbsolutePath server-pf) "--" "--store-path" "/srv.db"])))
          (finally
            (doseq [^java.io.File f (reverse (file-seq pf-dir))] (.delete f)))))))

  (testing "aot_compile split-last-form rejects unmatched closers and handles ##Inf, CR comments, #:: maps, and numeric boundaries"
    (let [split-last (requiring-resolve 'cordis.aot-compile/split-last-form)]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Unmatched delimiter"
            (split-last ") {:provides {:a 1}}")))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Unmatched delimiter"
            (split-last "(def x 1))")))
      (let [[prefix last-form _] (split-last "##Inf\n{:provides {:x 1}}")]
        (is (= "{:provides {:x 1}}" last-form))
        (is (clojure.string/includes? prefix "##Inf")))
      (let [[prefix last-form _] (split-last "1'{:provides {:x 1}}")]
        (is (= "1" prefix))
        (is (= "'{:provides {:x 1}}" last-form)
            "Numeric token must stop before macro char ' matching Clojure LispReader"))
      (let [[prefix last-form _] (split-last "-2'{:provides {:x 2}}")]
        (is (= "-2" prefix))
        (is (= "'{:provides {:x 2}}" last-form)))
      (let [[_ last-form _] (split-last "foo'bar {:provides {:x 3}}")]
        (is (= "{:provides {:x 3}}" last-form)))
      (let [[_ last-form _] (split-last "; cr-only comment\r{:provides {:cr 1}}")]
        (is (= "{:provides {:cr 1}}" last-form)))
      (let [[_ last-form _] (split-last "#::{:a 1}\n{:provides {:nsmap 1}}")]
        (is (= "{:provides {:nsmap 1}}" last-form)))
      ;; Side-effecting prefix runs exactly once during compile-plugin!
      (let [dir (.toFile (Files/createTempDirectory "cordis-aot-se" (make-array java.nio.file.attribute.FileAttribute 0)))
            out-dir (.toFile (Files/createTempDirectory "cordis-aot-out" (make-array java.nio.file.attribute.FileAttribute 0)))
            compile-plugin! (requiring-resolve 'cordis.aot-compile/compile-plugin!)
            counter (atom 0)]
        (try
          (spit (io/file dir "se_plug.clj")
                "(swap! (var-get (resolve 'cordis-test/*aot-side-effect-count*)) inc)\n##Inf\n; cr-comment\r{:provides {:se/val 42}}")
          (binding [*aot-side-effect-count* counter]
            (compile-plugin! (str dir) (str out-dir) "cordis/plugins/se_plug"))
          (is (= 1 @counter) "AOT compile-plugin! must evaluate side-effecting prefix exactly once")
          (finally
            (doseq [^java.io.File f (reverse (file-seq dir))] (.delete f))
            (doseq [^java.io.File f (reverse (file-seq out-dir))] (.delete f)))))))

  (testing "plugin-checkpoint restores dependent placements (missing default provides :child targeted by kept override)"
    (let [install-calls (atom 0)
          app (cordis/application)]
      (try
        ((:register-entrypoint app) :base 10)
        (let [src "(let [calls (var-get (resolve 'cordis-test/*checkpoint-install-calls*))]
                     {:target :base
                      :transform (fn [x] (inc x))
                      :install (fn [register!]
                                 (swap! calls inc)
                                 (try (register! :child 100)
                                      (catch clojure.lang.ExceptionInfo _ nil)))})"]
          (binding [*checkpoint-install-calls* install-calls]
            ((:define-plugin! app) "cordis/plugins/dep-cp" src)
            ((:attach! app) ((:load-plugin app) "cordis/plugins/dep-cp") :child)
            (is (= 11 ((:entrypoint-value app) :base)))
            (is (= 101 ((:entrypoint-value app) :child)))
            (let [cp ((:plugin-checkpoint app) "cordis/plugins/dep-cp")]
              (is (ifn? cp))
              ;; Case 1: detach both placements and restore via checkpoint
              ((:detach-plugin! app) "cordis/plugins/dep-cp" {:cascade? true})
              (reset! install-calls 0)
              (cp)
              (is (= 2 @install-calls) "Restore must execute installer at most once per restored handle")
              (is (= 11 ((:entrypoint-value app) :base)))
              (is (= 101 ((:entrypoint-value app) :child)))
              ;; Case 1b: detach default placement and reattach descriptor at a surplus override owning :child,
              ;; then restore via public checkpoint (must NOT throw Duplicate entrypoint :child!)
              ((:register-entrypoint app) :alt 50)
              (let [desc ((:load-plugin app) "cordis/plugins/dep-cp")]
                ((:detach-plugin! app) "cordis/plugins/dep-cp" {:cascade? true})
                ((:attach! app) desc :alt)
                (is (= 51 ((:entrypoint-value app) :alt)))
                (is (= 100 ((:entrypoint-value app) :child)))
                (reset! install-calls 0)
                (cp)
                (is (= 2 @install-calls))
                (is (= 50 ((:entrypoint-value app) :alt)))
                (is (= 11 ((:entrypoint-value app) :base)))
                (is (= 101 ((:entrypoint-value app) :child))))
              ;; Case 1c: surplus handle's :unmodifiable contract must still be enforced when a replacement handle reclaims the name
              (let [app2 (cordis/application)]
                (try
                  ((:register-entrypoint app2) :base 1)
                  ((:register-entrypoint app2) :alt 2)
                  ((:define-plugin! app2) "cordis/plugins/unmod-cp"
                   "{:target :base :transform inc :provides {:u/child 1} :options {:u/child {:unmodifiable true}}}")
                  (let [cp2 ((:plugin-checkpoint app2) "cordis/plugins/unmod-cp")]
                    ((:detach-plugin! app2) "cordis/plugins/unmod-cp" {:cascade? true})
                    ((:define-plugin! app2) "cordis/plugins/unmod-cp"
                     "{:target :base :transform inc :provides {:u/child 2} :options {:u/child {:unmodifiable true}}}"
                     {:target :alt})
                    ((:attach! app2) {:requires #{:u/child} :provides {:u/consumer :ok}})
                    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"unmodifiable"
                          (cp2))
                        "Checkpoint restore reclaiming a surplus handle's :unmodifiable entrypoint must enforce its contract"))
                  (finally
                    ((:close! app2)))))
              ;; Case 2: kept override placement + missing default placement in cordis.registry/restore-attachments
              (let [reg-restore (requiring-resolve 'cordis.registry/restore-attachments)
                    reg-attach (requiring-resolve 'cordis.registry/attach)
                    reg-eval (requiring-resolve 'cordis.registry/binding-value)
                    reg-initial @(requiring-resolve 'cordis.registry/initial)
                    reg-reg (requiring-resolve 'cordis.registry/register)
                    reg-quiesce (requiring-resolve 'cordis.registry/quiesce)
                    teardown (resolve 'cordis.registry/teardown-for-reload)
                    p (with-meta {:target :base
                                  :transform inc
                                  :install (fn [register!]
                                             (swap! install-calls inc)
                                             (try (register! :child 100)
                                                  (catch clojure.lang.ExceptionInfo _ nil)))}
                        {:cordis/source-id "dep-cp"})
                    s0 (-> reg-initial
                           (reg-reg nil :base 10 {})
                           (reg-attach p (Object.) {})
                           (reg-attach p (Object.) {:override :child}))
                    default-h (first (for [[h info] (:handles s0) :when (not (:has-override? info))] h))
                    ;; Tear down ONLY default-h (leaving {:override :child} live & dormant, with only :base active)
                    s-missing-default (reg-quiesce (teardown s0 [default-h] [default-h]))]
                (is (= [:base] (vec (sort (keys (:active-providers s-missing-default))))))
                (reset! install-calls 0)
                (let [s-restored (reg-restore s-missing-default "dep-cp" p [{} {:override :child}])]
                  (is (= 2 @install-calls))
                  (is (= 11 (reg-eval s-restored :base)))
                  (is (= 101 (reg-eval s-restored :child))))))))
        (finally
          ((:close! app))))))

  (testing "close! keeps generation namespace live during stop even when a delayed sweep races with snapshot closure"
    (let [stop-saw-ns (promise)
          stop-gate (java.util.concurrent.CountDownLatch. 1)
          ns-sym-box (atom nil)
          adapter {:adapter-version 1
                   :start (fn [{:keys [config]}]
                            (reset! ns-sym-box (:ns-sym config))
                            {:handle :ok :ns-sym (:ns-sym config) :v (:v config)})
                   :stop (fn [{:keys [ns-sym v]} _]
                           (when (= 2 v)
                             (.await stop-gate 3 java.util.concurrent.TimeUnit/SECONDS)
                             (deliver stop-saw-ns (some? (find-ns ns-sym))))
                           {:confirmed? true})}
          app (cordis/application {:resource-adapters {:check-ns adapter}
                                   :drain-timeout-ms 1000})]
      (try
        ;; Create a retired generation candidate first so :retired is non-empty when close! runs,
        ;; then reload to a second generation whose stop runs during close!
        ((:define-plugin! app) "cordis/plugins/close-ns-race"
         "{:resources {:r/ns {:adapter :check-ns :config {:ns-sym (ns-name *ns*) :v 1}}}}")
        ((:reload-plugin-source! app) "cordis/plugins/close-ns-race"
         "{:resources {:r/ns {:adapter :check-ns :config {:ns-sym (ns-name *ns*) :v 2}}}}")
        ;; Hold a resource lease on v2 while close! starts, then release so the lease-release sweep races close!
        (let [lease-entered (java.util.concurrent.CountDownLatch. 1)
              lease-release (java.util.concurrent.CountDownLatch. 1)
              lease-fut (future
                          ((:with-resource app) :r/ns
                           (fn [_]
                             (.countDown lease-entered)
                             (.await lease-release 3 java.util.concurrent.TimeUnit/SECONDS))))
              _ (is (.await lease-entered 3 java.util.concurrent.TimeUnit/SECONDS))
              close-fut (future ((:close! app) {:drain-timeout-ms 1000}))]
          ;; Wait briefly for close! to enter :closing / withdraw snapshot while lease holds drain
          (Thread/sleep 40)
          (.countDown lease-release)
          @lease-fut
          ;; Give any delayed lease-release sweep a chance to run BEFORE releasing stop-gate
          (Thread/sleep 40)
          (.countDown stop-gate)
          @close-fut
          (is (true? (deref stop-saw-ns 3000 :timeout))
              "Generation namespace must remain live during adapter :stop even if lease-release sweep races close!")
          (loop [tries 40]
            (when (and (pos? tries) (find-ns @ns-sym-box))
              (Thread/sleep 20)
              (recur (dec tries))))
          (is (nil? (find-ns @ns-sym-box))
              "Generation namespace must be reclaimed once close! settles"))
        (finally
          (.countDown stop-gate)
          ((:close! app)))))))

(defn -main [& _]
  (let [{:keys [fail error]} (run-tests 'cordis-test 'cordis-file-test 'cordis-resources-test)]
    (shutdown-agents)
    (when (pos? (+ fail error)) (System/exit 1))))
