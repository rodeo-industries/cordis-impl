(ns cordis-resources-test
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing run-tests]]
            [cordis :as cordis]
            [cordis.fs :as fs]
            [cordis.plugin-files :as pfiles]
            [cordis.resources :as res])
  (:import [java.nio.file Files]
           [java.util.concurrent CountDownLatch TimeUnit]))

;; ---- 1. Disjoint Slots (Algebra 1) ----

(deftest disjoint-slot-semantics-and-safety
  (let [{:keys [register-entrypoint entrypoint-value attach! detach!]} (cordis/application)]
    (register-entrypoint :routes {} {:ownership :disjoint
                                     :entry-accepts? (fn [_ v] (not= v :bad))})
    ;; Reject sorted-map base and contribution
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"plain persistent map"
          (register-entrypoint :sorted-bad (sorted-map :a 1) {:ownership :disjoint})))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"plain persistent map"
          (attach! {:extends {:routes {:merge-unique (sorted-map :a 1)}}})))
    ;; Reject non-unique ops on disjoint slot
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Only :assoc-unique and :merge-unique"
          (attach! {:extends {:routes {:assoc [:a 1]}}})))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Only :assoc-unique and :merge-unique"
          (attach! {:extends {:routes {:merge {:a 1}}}})))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Only :assoc-unique and :merge-unique"
          (attach! {:extends {:routes {:transform identity}}})))
    ;; nil-value presence still collides!
    (let [h1 (attach! {:extends {:routes {:assoc-unique [:k nil]}}})]
      (is (contains? (entrypoint-value :routes) :k))
      (is (nil? (get (entrypoint-value :routes) :k)))
      (let [ex (try (attach! {:extends {:routes {:assoc-unique [:k :v2]}}}) nil
                    (catch clojure.lang.ExceptionInfo e e))]
        (is (some? ex))
        (is (= :key-conflict (:reason (ex-data ex))))
        (is (= :k (:key (ex-data ex)))))
      ;; .invalidEntry takes precedence over .keyConflict!
      (let [ex (try (attach! {:extends {:routes {:merge-unique {:k :dup :z :bad}}}}) nil
                    (catch clojure.lang.ExceptionInfo e e))]
        (is (some? ex))
        (is (= :invalid-entry (:reason (ex-data ex))))
        (is (= :z (:key (ex-data ex)))))
      ;; Exact subtraction on detach
      (let [h2 (attach! {:extends {:routes {:merge-unique {:x 1 :y 2}}}})]
        (is (= {:k nil :x 1 :y 2} (entrypoint-value :routes)))
        (detach! h1)
        (is (= {:x 1 :y 2} (entrypoint-value :routes)))
        (detach! h2)
        (is (= {} (entrypoint-value :routes)))))))

(deftest quiescence-aware-resource-cascade
  ;; R owns :r/base; dormant H requires missing :gate, owns :r/mid (depends on :r/base) and provides :a;
  ;; B targets :a. Detaching R with {:cascade? true} must retire R -> H -> B together!
  (let [{:keys [attach! detach! list-fibers close!]} (cordis/application)]
    (try
      (let [h-r (attach! {:resources {:r/base {:adapter :state-cell :config {:init 1}}}
                          :provides {:ep/r true}})
            _h-h (attach! {:requires #{:missing/gate}
                           :resources {:r/mid {:adapter :state-cell
                                               :depends-on [:r/base]
                                               :config {:init 2}}}
                           :provides {:ep/a []}})
            _h-b (attach! {:extends {:ep/a {:conj :b}}})]
        (detach! h-r {:cascade? true})
        ;; Only the host-owned :cordis/resources entry fiber remains!
        (is (= 1 (count (list-fibers)))))
      (finally (close!)))))

;; ---- 2. Managed Resource Adapters & Reconciliation (Algebras 2 & 3) ----

(deftest builtin-adapters-and-zero-churn-reload
  (let [app (cordis/application)]
    (try
      ;; State-cell + executor + scheduler
      ((:define-plugin! app) "cordis/plugins/svc"
       "(let [cell (cordis/current-resource :svc/cell)
              exec (cordis/current-resource :svc/exec)
              sched (cordis/current-resource :svc/sched)]
          {:resources {:svc/cell {:adapter :state-cell :config {:init {:n 0}}}
                       :svc/exec {:adapter :executor :depends-on [:svc/cell] :config {:threads 2}}
                       :svc/sched {:adapter :scheduler :depends-on [:svc/cell :svc/exec] :config {:threads 1}}}
           :provides {:svc/api {:inc! (fn [] ((:with-resource cell) (fn [a] (swap! a update :n inc))))
                                :read (fn [] ((:with-resource cell) deref))
                                :submit (fn [f] ((:submit-leased! exec) f))
                                :schedule-once (fn [ms f] ((:schedule-once-leased! sched) ms f))}}})")
      (let [api ((:entrypoint-value app) :svc/api)
            insts-before (:current ((:inspect-resources app)))]
        (is (= {:n 1} ((:inc! api))))
        ;; Reload with identical resource specs -> ZERO CHURN (exact same incarnation IDs & preserved state!)
        ((:reload-plugin-source! app) "cordis/plugins/svc"
         "(let [cell (cordis/current-resource :svc/cell)
                exec (cordis/current-resource :svc/exec)
                sched (cordis/current-resource :svc/sched)]
            {:resources {:svc/cell {:adapter :state-cell :config {:init {:n 0}}}
                         :svc/exec {:adapter :executor :depends-on [:svc/cell] :config {:threads 2}}
                         :svc/sched {:adapter :scheduler :depends-on [:svc/cell :svc/exec] :config {:threads 1}}}
             :provides {:svc/api {:inc! (fn [] ((:with-resource cell) (fn [a] (swap! a update :n inc))))
                                  :read (fn [] ((:with-resource cell) deref))
                                  :submit (fn [f] ((:submit-leased! exec) f))
                                  :schedule-once (fn [ms f] ((:schedule-once-leased! sched) ms f))
                                  :v 2}}})")
        (is (= insts-before (:current ((:inspect-resources app)))))
        (is (= {:n 1} ((:read ((:entrypoint-value app) :svc/api)))))
        ;; Leased executor & scheduler work
        (let [p (promise)]
          @((:submit ((:entrypoint-value app) :svc/api)) #(deliver p :from-exec))
          (is (= :from-exec @p)))
        (let [p2 (promise)]
          ((:schedule-once ((:entrypoint-value app) :svc/api)) 10 #(deliver p2 :from-sched))
          (is (= :from-sched (deref p2 2000 :timeout)))))
      (let [summary ((:close! app))]
        (is (= 3 (count (:closed summary))))
        (is (empty? (:faults summary))))
      (finally ((:close! app))))))

(deftest http-client-jdk-version-policy
  ;; Deterministic rejection on JDK < 21
  (let [app-old (cordis/application {:resource-adapters {:http-client (res/make-http-client-adapter (constantly 17))}})]
    (try
      (let [ex (try
                 ((:attach! app-old) {:resources {:net/client {:adapter :http-client :config {:connect-timeout-ms 1000}}}})
                 nil
                 (catch clojure.lang.ExceptionInfo e e))]
        (is (some? ex))
        (is (= :unsupported-jdk-http-client-close (:reason (ex-data ex)))))
      (finally ((:close! app-old)))))
  ;; On actual JVM >= 21, real HttpClient starts and confirms close
  (when (>= (.feature (Runtime/version)) 21)
    (let [app (cordis/application)]
      ((:attach! app) {:resources {:net/client {:adapter :http-client :config {:connect-timeout-ms 1500}}}})
      (is (some? ((:resource-value app) :net/client)))
      (let [summary ((:close! app))]
        (is (= 1 (count (:closed summary))))
        (is (empty? (:faults summary)))))))

(deftest exclusive-cutover-graceful-drain
  (let [started-events (atom [])
        stopped-events (atom [])
        custom-adapter {:adapter-version 1
                        :start (fn [{:keys [inst config]}]
                                 (swap! started-events conj [inst config])
                                 {:handle {:inst inst :cfg config}})
                        :stop (fn [{:keys [handle]} _]
                                (swap! stopped-events conj (:inst handle))
                                {:confirmed? true})}
        app (cordis/application {:resource-adapters {:custom custom-adapter}
                                 :drain-timeout-ms 2000})]
    (try
      ;; First install of exclusive resource into empty store takes Branch A!
      ((:define-plugin! app) "cordis/plugins/ex"
       "{:resources {:ex/lock {:adapter :custom :overlap :exclusive :conflict-key [:k] :config {:v 1}}}}")
      (is (= [[0 {:v 1}]] @started-events))
      ;; Cross-thread graceful drain via with-resource before exclusive replacement:
      (let [entered-latch (CountDownLatch. 1)
            release-latch (CountDownLatch. 1)
            reader-fut (future
                         ((:with-resource app) :ex/lock
                          (fn [h]
                            (.countDown entered-latch)
                            (.await release-latch 2 TimeUnit/SECONDS)
                            h)))
            _ (is (.await entered-latch 2 TimeUnit/SECONDS))
            writer-fut (future
                         ((:reload-plugin-source! app) "cordis/plugins/ex"
                          "{:resources {:ex/lock {:adapter :custom :overlap :exclusive :conflict-key [:k] :config {:v 2}}}}"))]
        ;; Give writer time to enter withdrawal; v2 must NOT start while reader holds lease!
        (Thread/sleep 60)
        (is (= [[0 {:v 1}]] @started-events))
        (.countDown release-latch)
        (is (= {:inst 0 :cfg {:v 1}} @reader-fut))
        @writer-fut
        (is (= [0] @stopped-events))
        (is (= [[0 {:v 1}] [1 {:v 2}]] @started-events)))
      (finally ((:close! app))))))

(deftest fault-resolution-and-rollback-sweep
  (let [fail-stop? (atom true)
        stopped (atom [])
        flaky-adapter {:adapter-version 1
                       :start (fn [{:keys [inst config]}]
                                (when (:fail-start? config)
                                  (throw (ex-info "boom start" {:reason :start-boom
                                                                :cordis/zero-allocation? true})))
                                {:handle inst})
                       :stop (fn [{:keys [handle]} _]
                               (if @fail-stop?
                                 {:confirmed? false :error "stop-failed-once"}
                                 (do (swap! stopped conj handle) {:confirmed? true})))}
        app (cordis/application {:resource-adapters {:flaky flaky-adapter}
                                 :drain-timeout-ms 500})]
    (try
      ;; 1. Partial start failure triggers reverse staged sweep!
      (reset! fail-stop? false)
      (is (thrown? clojure.lang.ExceptionInfo
            ((:attach! app) {:resources {:a {:adapter :flaky :config {}}
                                         :b {:adapter :flaky :depends-on [:a] :config {:fail-start? true}}}})))
      (is (= [0] @stopped))
      (is (empty? (:current ((:inspect-resources app)))))
      ;; 2. Faulted stop + resolve-fault! (:adapter-confirmed)
      ((:define-plugin! app) "cordis/plugins/f"
       "{:resources {:f/one {:adapter :flaky :overlap :exclusive :conflict-key [:f] :config {:v 1}}}}")
      (reset! fail-stop? true)
      ((:detach-plugin! app) "cordis/plugins/f")
      ;; Wait briefly for background stop to record fault
      (loop [tries 40]
        (when (and (pos? tries) (empty? ((:faults app))))
          (Thread/sleep 20)
          (recur (dec tries))))
      (let [faults ((:faults app))]
        (is (= 1 (count faults)))
        (let [fault-inst (:inst (first faults))]
          ;; Pre-withdrawal rejection of new exclusive resource while blocker is faulted!
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"faulted"
                ((:attach! app) {:resources {:f/one {:adapter :flaky :overlap :exclusive :conflict-key [:f] :config {:v 2}}}})))
          ;; Retry stop succeeds once adapter recovers!
          (reset! fail-stop? false)
          ((:resolve-fault! app) fault-inst :adapter-confirmed)
          (is (empty? ((:faults app))))))
      (finally ((:close! app))))))

(deftest close-idempotence-and-post-close-rejection
  (let [app (cordis/application)]
    ((:define-plugin! app) "cordis/plugins/preview"
     "{:resources {:p/cell {:adapter :state-cell :config {:init :v1}}}
       :provides {:p/val :v1}}")
    (let [s1 ((:close! app))
          s2 ((:close! app))]
      (is (= 1 (count (:closed s1))))
      (is (empty? (:faults s1)))
      (is (= s1 s2))
      ;; Post-close edits and resource access are rejected!
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"not open"
            ((:register-entrypoint app) :after-close 1)))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"not open"
            ((:with-resource app) :p/cell (fn [_] :nope))))
      (let [ex (try ((:resource-value app) :p/cell) nil
                    (catch clojure.lang.ExceptionInfo e e))]
        (is (some? ex))
        (is (= :app-closing (:reason (ex-data ex))))))))

(deftest builtin-adapters-registry
  (is (= #{:state-cell :executor :scheduler :http-client}
         (set (keys (res/builtin-adapters))))))

;; ---- 3. Host Invariants & Regression Tests ----

(deftest redteam-cordis-resources-reserved-and-owner-integrity
  (let [app (cordis/application)]
    (try
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"reserved"
            ((:register-entrypoint app) :cordis/resources {})))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"reserved"
            ((:attach! app) {:provides {:cordis/resources {}}})))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"reserved"
            ((:attach! app) {:extends {:cordis/resources {:assoc-unique [:k {}]}}})))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"reserved"
            ((:attach! app) {:target :cordis/resources :transform identity})))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"reserved"
            ((:attach! app) {:install (fn [reg!] (reg! :cordis/resources {}))})))
      ;; Forged :owner inside :resources must be overwritten by the host
      ((:define-plugin! app) "cordis/plugins/forge-owner"
       "{:resources {:rt/cell {:adapter :state-cell :owner :host-forged}}}")
      (let [desired ((:entrypoint-value app) :cordis/resources)]
        (is (= "cordis/plugins/forge-owner" (get-in desired [:rt/cell :owner]))))
      (finally ((:close! app))))))

(deftest redteam-canonical-key-compare-timsort-and-numeric-types
  (let [app (cordis/application)]
    (try
      ((:register-entrypoint app) :rt/disjoint {} {:ownership :disjoint})
      ;; 40+ mixed-type keys that previously triggered TimSort 3-cycles + 0 vs 0.0 collisions
      (let [mixed-keys (concat [nil true false 0 0.0 -0.0 1 1.0 2N 2M 3/2
                                "a" "b" :a :b :ns/a :ns/b 'sym]
                               (for [i (range 25)]
                                 (case (mod i 4)
                                   0 i
                                   1 (double i)
                                   2 (str "s" i)
                                   3 (keyword (str "k" i)))))
            m (into {} (map-indexed (fn [idx k] [k idx]) mixed-keys))]
        ((:attach! app) {:extends {:rt/disjoint {:merge-unique m}}})
        (let [v ((:entrypoint-value app) :rt/disjoint)]
          (is (= (count m) (count v)))
          (is (not= (get v 0) (get v 0.0)))))
      (finally ((:close! app))))))

(deftest redteam-drain-timeout-and-duplicate-conflict-key
  (testing "gate-trigger-timeout matches Drain.lean: requires live leases and quarantines on depLeases"
    (let [g0 (-> (res/gate-reserve 0 :force-destroy)
                 res/gate-activate
                 (res/gate-begin-drain 10))]
      ;; No leases -> nil (normal stop should claim instead)
      (is (nil? (res/gate-trigger-timeout g0 10))))
    (let [g1 (-> (res/gate-reserve 0 :force-destroy)
                 res/gate-activate
                 (res/gate-acquire-dep 99)
                 (res/gate-begin-drain 10))
          g2 (res/gate-trigger-timeout g1 10)]
      ;; Non-empty dep-leases under :force-destroy must quarantine (never nil / spin)
      (is (= :quarantined (get-in g2 [:phase :tag])))))
  (testing "validate-spec-map! rejects duplicate :conflict-key across distinct exclusive resources"
    (let [app (cordis/application)]
      (try
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Duplicate exclusive :conflict-key"
              ((:attach! app)
               {:resources {:rt/e1 {:adapter :state-cell :overlap :exclusive :conflict-key [:port 8080]}
                            :rt/e2 {:adapter :state-cell :overlap :exclusive :conflict-key [:port 8080]}}})))
        (finally ((:close! app)))))))

(deftest redteam-close-vs-branch-a-race
  (testing "concurrent close! waits for in-flight Branch A start and leaves zero :open zombies"
    (let [entered (promise)
          proceed (promise)
          slow-adapter {:adapter-version 1
                        :start (fn [_]
                                 (deliver entered true)
                                 @proceed
                                 {:handle (atom :alive)})
                        :stop (fn [_ _] {:confirmed? true})}
          app (cordis/application {:resource-adapters {:slow slow-adapter}
                                   :drain-timeout-ms 1000})]
      (let [attach-fut (future
                         (try
                           ((:attach! app) {:resources {:rt/slow {:adapter :slow}}})
                           :attached
                           (catch Throwable e e)))
            _ (is (true? (deref entered 2000 false)))
            close-fut (future ((:close! app) {:drain-timeout-ms 1000}))]
        (Thread/sleep 40)
        (deliver proceed true)
        (let [_ @attach-fut
              summary @close-fut
              insp ((:inspect-resources app))]
          (is (= :closed (:app-phase insp)))
          (is (every? #(= :closed (get-in % [:phase :tag])) (:incarnations insp)))
          (is (empty? (:faults summary))))))))

(deftest review-p2-ratio-canonical-key-compare-and-strict-utf8
  (testing "nonterminating Ratio keys like 1/3 never throw ArithmeticException in disjoint slots"
    (let [app (cordis/application)]
      (try
        ((:register-entrypoint app) :rt/ratios {} {:ownership :disjoint})
        (let [m {1/3 :third 2/3 :two-thirds 1/7 :seventh 1/2 :half-ratio 0.5M :half-dec 0.25M :quarter-dec}]
          ((:attach! app) {:extends {:rt/ratios {:merge-unique m}}})
          (is (= m ((:entrypoint-value app) :rt/ratios))))
        (finally ((:close! app))))))

  (testing "plugin_files rejects malformed UTF-8 and preserves exact raw-byte SHA-256 digest"
    (let [tmp-dir (Files/createTempDirectory "cordis-utf8-test" (make-array java.nio.file.attribute.FileAttribute 0))
          bad-file (.resolve tmp-dir "bad.clj")
          good-file (.resolve tmp-dir "good.clj")
          no-opts (make-array java.nio.file.OpenOption 0)]
      (try
        (Files/write bad-file (byte-array [(unchecked-byte 0xff) (unchecked-byte 0xfe) (byte \{) (byte \})]) no-opts)
        (let [ex (try (pfiles/read-source-file bad-file) nil
                      (catch clojure.lang.ExceptionInfo e e))]
          (is (some? ex))
          (is (= :invalid-utf8 (:reason (ex-data ex)))))
        (let [raw-bytes (.getBytes "{:provides {:u \"héllo-λ\"}}" java.nio.charset.StandardCharsets/UTF_8)
              expected-digest (fs/sha256-hex raw-bytes)
              seen (atom nil)]
          (Files/write good-file raw-bytes no-opts)
          (pfiles/evaluate-checked good-file {} #(reset! seen %))
          (is (= expected-digest (:digest @seen)))
          (is (= {:provides {:u "héllo-λ"}} (:descriptor @seen))))
        (finally
          (Files/deleteIfExists bad-file)
          (Files/deleteIfExists good-file)
          (Files/deleteIfExists tmp-dir))))))

(deftest review-p1-leased-cancellation
  (testing "submit-leased! pre-run cancel releases lease with zero leak; mid-run cancel waits for finally"
    (let [app (cordis/application)]
      (try
        ((:attach! app) {:resources {:ex/pool {:adapter :executor :config {:threads 1}}}})
        (let [started (CountDownLatch. 1)
              release-t1 (CountDownLatch. 1)
              t2-ran (atom false)
              f1 ((:submit-leased! app) :ex/pool
                  (fn []
                    (.countDown started)
                    (try (.await release-t1 2 TimeUnit/SECONDS)
                         (catch InterruptedException _
                           (.await release-t1 2 TimeUnit/SECONDS)))
                    :t1-done))
              _ (is (.await started 2 TimeUnit/SECONDS))
              ;; f2 is strictly queued behind f1 on the 1-thread executor
              f2 ((:submit-leased! app) :ex/pool (fn [] (reset! t2-ran true) :t2-done))
              leases-before (count (:ext-leases (first (:incarnations ((:inspect-resources app))))))]
          (is (= 2 leases-before))
          ;; Cancel queued f2 -> must release f2's lease immediately!
          (is (true? (.cancel ^java.util.concurrent.Future f2 false)))
          (is (= 1 (count (:ext-leases (first (:incarnations ((:inspect-resources app))))))))
          (is (false? @t2-ran))
          ;; Cancel running f1 (mayInterrupt=false) -> lease MUST remain held until f1 finishes!
          (.cancel ^java.util.concurrent.Future f1 false)
          (is (= 1 (count (:ext-leases (first (:incarnations ((:inspect-resources app))))))))
          (.countDown release-t1)
          ;; Wait briefly for f1 finally to release lease
          (loop [tries 50]
            (when (and (pos? tries) (seq (:ext-leases (first (:incarnations ((:inspect-resources app)))))))
              (Thread/sleep 10)
              (recur (dec tries))))
          (is (empty? (:ext-leases (first (:incarnations ((:inspect-resources app)))))))
          (let [summary ((:close! app))]
            (is (= 1 (count (:closed summary))))
            (is (empty? (:quarantined summary)))))
        (finally ((:close! app))))))

  (testing "schedule-once-leased! mid-run cancel does not release lease while body is running"
    (let [app (cordis/application)]
      (try
        ((:attach! app) {:resources {:sc/pool {:adapter :scheduler :config {:threads 1}}}})
        (let [in-body (CountDownLatch. 1)
              release-body (CountDownLatch. 1)
              task1 ((:schedule-once-leased! app) :sc/pool 1
                     (fn []
                       (.countDown in-body)
                       (try (.await release-body 2 TimeUnit/SECONDS)
                            (catch InterruptedException _
                              (.await release-body 2 TimeUnit/SECONDS)))))
              _ (is (.await in-body 2 TimeUnit/SECONDS))
              ;; Pre-run cancel on far-future task2 releases immediately
              task2 ((:schedule-once-leased! app) :sc/pool 60000 (fn [] :never))
              _ (is (= 2 (count (:ext-leases (first (:incarnations ((:inspect-resources app))))))))
              _ (is (true? ((:cancel! task2) false)))
              _ (is (= 1 (count (:ext-leases (first (:incarnations ((:inspect-resources app))))))))]
          ;; Mid-run cancel on task1 MUST NOT release its lease while body is still running!
          ((:cancel! task1) false)
          (is (= 1 (count (:ext-leases (first (:incarnations ((:inspect-resources app))))))))
          (.countDown release-body)
          (loop [tries 50]
            (when (and (pos? tries) (seq (:ext-leases (first (:incarnations ((:inspect-resources app)))))))
              (Thread/sleep 10)
              (recur (dec tries))))
          (is (empty? (:ext-leases (first (:incarnations ((:inspect-resources app)))))))
          (let [summary ((:close! app))]
            (is (= 1 (count (:closed summary))))
            (is (empty? (:quarantined summary)))))
        (finally ((:close! app)))))))

(deftest review-p1-executor-shutdown-on-close
  (testing "FinishClose shuts down retire-exec and stop-exec cleanly"
    (let [rm (res/make-resource-manager {:default-drain-timeout-ms 1000})]
      ((:reconcile-commit! rm)
       {:tc/cell {:adapter :state-cell :config {:init :v1}}}
       (fn [] :ok))
      (let [summary ((:close-app! rm) {})]
        (is (empty? (:quarantined summary)))
        (is (empty? (:stopping-in-progress summary)))
        (is (true? (.isShutdown ^java.util.concurrent.ExecutorService (:retire-exec rm))))
        (is (true? (.isShutdown ^java.util.concurrent.ExecutorService (:stop-exec rm))))))))

(deftest review-r2-schedule-once-cancel
  (testing "schedule-once-leased! wrapped ScheduledFuture direct .cancel releases lease and zero-delay leaves @tracked empty"
    (let [app (cordis/application)]
      (try
        ((:attach! app) {:resources {:sc/r2 {:adapter :scheduler :config {:threads 2}}}})
        (let [task ((:schedule-once-leased! app) :sc/r2 60000 (fn [] :never))
              sched-inc (first (filter #(= :sc/r2 (:id %)) (:incarnations ((:inspect-resources app)))))]
          (is (= 1 (count (:ext-leases sched-inc))))
          ;; Cancel directly on (:future handle) — NOT via :cancel!
          (let [^java.util.concurrent.ScheduledFuture sf (:future task)]
            (is (true? (.cancel sf false)))
            (is (true? (.isCancelled sf)))
            (is (true? (.isDone sf))))
          (let [sched-after (first (filter #(= :sc/r2 (:id %)) (:incarnations ((:inspect-resources app)))))
                tracked (:tracked ((:resource-value app) :sc/r2))]
            (is (empty? (:ext-leases sched-after)))
            (is (empty? @tracked))))

        ;; Zero-delay stress test: 100 zero-delay scheduled tasks must ALL complete cleanly and leave @tracked empty!
        (let [n 100
              latch (CountDownLatch. n)]
          (dotimes [_ n]
            ((:schedule-once-leased! app) :sc/r2 0 (fn [] (.countDown latch))))
          (is (.await latch 5 TimeUnit/SECONDS))
          (let [tracked (:tracked ((:resource-value app) :sc/r2))]
            (loop [tries 100]
              (when (and (pos? tries)
                         (or (seq @tracked)
                             (seq (:ext-leases (first (filter #(= :sc/r2 (:id %))
                                                              (:incarnations ((:inspect-resources app)))))))))
                (Thread/sleep 10)
                (recur (dec tries))))
            (is (empty? @tracked))
            (is (empty? (:ext-leases (first (filter #(= :sc/r2 (:id %))
                                                    (:incarnations ((:inspect-resources app))))))))))
        (let [summary ((:close! app))]
          (is (= 1 (count (:closed summary))))
          (is (empty? (:quarantined summary))))
        (finally ((:close! app)))))))

(deftest review-r4-streaming-source-byte-cap
  (testing "Streaming :max-source-bytes cap rejects oversized plugin files before full read"
    (let [tmp-dir (Files/createTempDirectory "cordis-cap-size" (make-array java.nio.file.attribute.FileAttribute 0))
          exact-file (.resolve tmp-dir "exact.clj")
          over-file (.resolve tmp-dir "over.clj")
          big-file (.resolve tmp-dir "big.clj")
          no-opts (make-array java.nio.file.OpenOption 0)]
      (try
        (let [base "{:provides {:ok 1}}"
              pad-exact (apply str (repeat (- 64 (count base)) " "))
              exact-str (str base pad-exact)
              over-str (str exact-str " ")
              big-str (str base "\n" (apply str (repeat 200000 "; padding-line\n")))]
          (Files/write exact-file (.getBytes exact-str java.nio.charset.StandardCharsets/UTF_8) no-opts)
          (Files/write over-file (.getBytes over-str java.nio.charset.StandardCharsets/UTF_8) no-opts)
          (Files/write big-file (.getBytes big-str java.nio.charset.StandardCharsets/UTF_8) no-opts)
          (is (= exact-str (:source-str (pfiles/read-source-file exact-file {:max-source-bytes 64}))))
          (let [ex (try (pfiles/read-source-file over-file {:max-source-bytes 64}) nil
                        (catch clojure.lang.ExceptionInfo e e))]
            (is (some? ex))
            (is (= :source-too-large (:reason (ex-data ex))))
            (is (= 64 (:max-source-bytes (ex-data ex)))))
          (let [ex (try (pfiles/read-source-file big-file) nil
                        (catch clojure.lang.ExceptionInfo e e))]
            (is (some? ex))
            (is (= :source-too-large (:reason (ex-data ex))))
            (is (= pfiles/default-max-source-bytes (:max-source-bytes (ex-data ex)))))
          (let [app (cordis/application {:plugin-path [(str tmp-dir)]
                                         :max-source-bytes 64})]
            (try
              ((:register-plugin! app) "cordis/plugins/exact")
              (is (= 1 ((:entrypoint-value app) :ok)))
              (let [ex-disk (try ((:register-plugin! app) "cordis/plugins/over") nil
                                 (catch clojure.lang.ExceptionInfo e e))]
                (is (some? ex-disk))
                (is (= :source-too-large (:reason (ex-data ex-disk)))))
              (let [ex-mem (try ((:define-plugin! app) "cordis/plugins/mem-over" over-str) nil
                                (catch clojure.lang.ExceptionInfo e e))]
                (is (some? ex-mem))
                (is (= :source-too-large (:reason (ex-data ex-mem)))))
              (finally ((:close! app))))))
        (finally
          (Files/deleteIfExists exact-file)
          (Files/deleteIfExists over-file)
          (Files/deleteIfExists big-file)
          (Files/deleteIfExists tmp-dir))))))

(deftest review-r5-executor-and-scheduler-forced-shutdown-releases-queued-leases
  (testing "forced executor shutdownNow on plugin retirement releases queued task's lease"
    (let [app (cordis/application {:drain-timeout-ms 150})]
      (try
        (let [h-exec ((:attach! app) {:resources {:ex/p29 {:adapter :executor
                                                           :config {:threads 1 :stop-timeout-ms 500}
                                                           :timeout-policy :force-destroy
                                                           :drain-timeout-ms 120}}})
              t1-started (CountDownLatch. 1)
              t1-interrupted (CountDownLatch. 1)
              t2-ran (atom false)]
          ((:submit-leased! app) :ex/p29
           (fn []
             (.countDown t1-started)
             (try
               (Thread/sleep 10000)
               (catch InterruptedException _
                 (.countDown t1-interrupted)))))
          (is (.await t1-started 2 TimeUnit/SECONDS))
          (let [^java.util.concurrent.Future f2 ((:submit-leased! app) :ex/p29
                                                 (fn [] (reset! t2-ran true) :never))]
            (is (= 2 (count (:ext-leases (first (:incarnations ((:inspect-resources app))))))))
            ((:detach! app) h-exec)
            (is (.await t1-interrupted 3 TimeUnit/SECONDS))
            (loop [tries 100]
              (let [ex-inc (first (filter #(= :ex/p29 (:id %)) (:incarnations ((:inspect-resources app)))))]
                (when (and (pos? tries) (not= :closed (:tag (:phase ex-inc))))
                  (Thread/sleep 20)
                  (recur (dec tries)))))
            (let [ex-inc (first (filter #(= :ex/p29 (:id %)) (:incarnations ((:inspect-resources app)))))]
              (is (false? @t2-ran) "Queued task must not have run after shutdownNow")
              (is (true? (.isCancelled f2)) "Queued task Future must be marked cancelled")
              (is (true? (.isDone f2)) "Queued task Future must be marked done")
              (is (empty? (:ext-leases ex-inc)) "Zero stranded ext-leases on :ex/p29")
              (is (= :closed (:tag (:phase ex-inc))))))
          (let [summary ((:close! app))]
            (is (= 1 (count (:closed summary))))
            (is (empty? (:quarantined summary)))
            (is (empty? (:faults summary)))))
        (finally ((:close! app))))))

  (testing "forced scheduler stop on plugin retirement releases queued task's lease"
    (let [app (cordis/application {:drain-timeout-ms 150})]
      (try
        (let [h-sched ((:attach! app) {:resources {:sc/p29s {:adapter :scheduler
                                                             :config {:threads 1 :stop-timeout-ms 500}
                                                             :timeout-policy :force-destroy
                                                             :drain-timeout-ms 100}}})
              t1-started (CountDownLatch. 1)
              t1-interrupted (CountDownLatch. 1)
              t2-ran (atom false)]
          ((:schedule-once-leased! app) :sc/p29s 0
           (fn []
             (.countDown t1-started)
             (try (Thread/sleep 10000)
                  (catch InterruptedException _ (.countDown t1-interrupted)))))
          (is (.await t1-started 2 TimeUnit/SECONDS))
          (let [t2 ((:schedule-once-leased! app) :sc/p29s 60000 (fn [] (reset! t2-ran true) :never))]
            ((:detach! app) h-sched)
            (is (.await t1-interrupted 3 TimeUnit/SECONDS))
            (loop [tries 100]
              (let [sc-inc (first (filter #(= :sc/p29s (:id %)) (:incarnations ((:inspect-resources app)))))]
                (when (and (pos? tries) (not= :closed (:tag (:phase sc-inc))))
                  (Thread/sleep 20)
                  (recur (dec tries)))))
            (let [sc-inc (first (filter #(= :sc/p29s (:id %)) (:incarnations ((:inspect-resources app)))))
                  ^java.util.concurrent.ScheduledFuture sf (:future t2)]
              (is (false? @t2-ran))
              (is (true? (.isCancelled sf)))
              (is (empty? (:ext-leases sc-inc)))))
          (let [summary ((:close! app))]
            (is (= 1 (count (:closed summary))))
            (is (empty? (:quarantined summary)))
            (is (empty? (:faults summary)))))
        (finally ((:close! app))))))

  (testing "executor graceful-stop timeout fallback to shutdownNow also releases queued leases"
    (let [app (cordis/application)]
      (try
        ((:attach! app) {:resources {:ex/p29f {:adapter :executor
                                               :config {:threads 1 :stop-timeout-ms 80}}}})
        (let [t1-started (CountDownLatch. 1)
              t1-interrupted (CountDownLatch. 1)
              t2-ran (atom false)
              ex-handle ((:resource-value app) :ex/p29f)
              adapter (res/make-executor-adapter)]
          ((:submit-leased! app) :ex/p29f
           (fn []
             (.countDown t1-started)
             (try (Thread/sleep 10000)
                  (catch InterruptedException _ (.countDown t1-interrupted)))))
          (is (.await t1-started 2 TimeUnit/SECONDS))
          (let [^java.util.concurrent.Future f2 ((:submit-leased! app) :ex/p29f
                                                 (fn [] (reset! t2-ran true) :never))]
            (let [stop-res ((:stop adapter)
                            {:pool (:executor ex-handle)
                             :tracked (:tracked ex-handle)
                             :reg-lock (:reg-lock ex-handle)
                             :closed-flag (:closed-flag ex-handle)
                             :stop-timeout-ms 80}
                            {:forced? false})]
              (is (true? (:confirmed? stop-res))))
            (is (.await t1-interrupted 2 TimeUnit/SECONDS))
            (loop [tries 100]
              (let [ex-inc (first (filter #(= :ex/p29f (:id %)) (:incarnations ((:inspect-resources app)))))]
                (when (and (pos? tries) (seq (:ext-leases ex-inc)))
                  (Thread/sleep 15)
                  (recur (dec tries)))))
            (let [ex-inc (first (filter #(= :ex/p29f (:id %)) (:incarnations ((:inspect-resources app)))))]
              (is (false? @t2-ran))
              (is (true? (.isCancelled f2)))
              (is (empty? (:ext-leases ex-inc)))))
          (let [summary ((:close! app))]
            (is (= 1 (count (:closed summary))))
            (is (empty? (:quarantined summary)))))
        (finally ((:close! app)))))))

(deftest review-r6-periodic-scheduler-cancellation-aware-future
  (testing "direct (.cancel (:future h) false) on schedule-periodic-leased! removes @tracked entry and leaves zero leaked leases"
    (let [app (cordis/application)]
      (try
        ((:attach! app) {:resources {:sc/r6 {:adapter :scheduler :config {:threads 1}}}})
        (let [ticks (atom 0)
              h ((:schedule-periodic-leased! app) :sc/r6 60000 60000 #(swap! ticks inc))
              tracked (:tracked ((:resource-value app) :sc/r6))
              ^java.util.concurrent.ScheduledFuture sf (:future h)]
          (is (= 1 (count @tracked)) "Periodic future must be registered in @tracked")
          (is (true? (.cancel sf false)))
          (is (true? (.isCancelled sf)))
          (is (true? (.isDone sf)))
          (is (empty? @tracked) "Direct .cancel on periodic :future must untrack immediately")
          (let [sched-inc (first (filter #(= :sc/r6 (:id %)) (:incarnations ((:inspect-resources app)))))]
            (is (empty? (:ext-leases sched-inc)))
            (is (= 0 @ticks))))
        ;; Also verify cancelling an actively-ticking periodic future directly with mayInterrupt=true
        (let [first-tick (CountDownLatch. 1)
              tick-count (atom 0)
              h ((:schedule-periodic-leased! app) :sc/r6 1 20
                 (fn []
                   (swap! tick-count inc)
                   (.countDown first-tick)))
              ^java.util.concurrent.ScheduledFuture sf (:future h)
              tracked (:tracked ((:resource-value app) :sc/r6))]
          (is (.await first-tick 2 TimeUnit/SECONDS))
          (.cancel sf true)
          (is (true? (.isCancelled sf)))
          (is (true? (.isDone sf)))
          (is (empty? @tracked) "Direct .cancel(true) on periodic :future must untrack immediately"))
        (let [summary ((:close! app))]
          (is (= 1 (count (:closed summary))))
          (is (empty? (:quarantined summary)))
          (is (empty? (:faults summary))))
        (finally ((:close! app)))))))

(deftest state-cell-stop-notifies-map-subscribers-test
  (testing ":state-cell :stop invokes (:on-event sub) for map subscribers as well as bare fn subscribers"
    (let [adapter (res/make-state-cell-adapter)
          seen (atom [])
          {:keys [handle] :as inst}
          ((:start adapter) {:id :bus
                             :config {:init {:subs {:map-sub {:on-event (fn [ev] (swap! seen conj [:map ev]))
                                                              :meta :kept}
                                                    :fn-sub  (fn [ev] (swap! seen conj [:fn ev]))}}
                                      :close-event {:type :bus-closed}
                                      :close-notify-key :subs}})]
      (is (some? @handle))
      (let [res ((:stop adapter) inst {})]
        (is (true? (:confirmed? res)))
        (is (nil? @handle))
        (is (= #{[:map {:type :bus-closed}] [:fn {:type :bus-closed}]} (set @seen)))))))

(deftest phase2-resolve-fault-blocks-concurrent-double-stop
  (testing "concurrent resolve-fault! :adapter-confirmed calls never invoke adapter :stop twice simultaneously"
    (let [fail-first? (atom true)
          stop-calls (atom 0)
          retry-entered (CountDownLatch. 1)
          retry-release (CountDownLatch. 1)
          adapter {:adapter-version 1
                   :start (fn [_] {:handle :h})
                   :stop (fn [_ _]
                           (if (compare-and-set! fail-first? true false)
                             {:confirmed? false :error "transient-stop-failure"}
                             (do
                               (swap! stop-calls inc)
                               (.countDown retry-entered)
                               (.await retry-release 5 TimeUnit/SECONDS)
                               {:confirmed? true})))}
          app (cordis/application {:resource-adapters {:flaky adapter}
                                   :drain-timeout-ms 500})]
      (try
        (let [h ((:attach! app) {:resources {:rf/x {:adapter :flaky :config {}}}})]
          ((:detach! app) h)
          ;; Wait for background drain driver to record :stop-failed
          (loop [n 0]
            (when (and (empty? ((:faults app))) (< n 100))
              (Thread/sleep 20)
              (recur (inc n))))
          (let [faults ((:faults app))
                inst (:inst (first faults))]
            (is (= 1 (count faults)))
            (let [f1 (future ((:resolve-fault! app) inst :adapter-confirmed))]
              (is (.await retry-entered 2 TimeUnit/SECONDS))
              ;; Second concurrent resolve-fault! must reject immediately with :resolve-in-progress
              (let [err2 (try ((:resolve-fault! app) inst :adapter-confirmed)
                              nil
                              (catch clojure.lang.ExceptionInfo e e))]
                (is (some? err2))
                (is (= :resolve-in-progress (:reason (ex-data err2)))))
              ;; Operator-force-ack while :adapter-confirmed stop is running must also reject
              (let [err3 (try ((:resolve-fault! app) inst :operator-force-ack)
                              nil
                              (catch clojure.lang.ExceptionInfo e e))]
                (is (some? err3))
                (is (= :resolve-in-progress (:reason (ex-data err3)))))
              (.countDown retry-release)
              (is (true? (:resolved? @f1)))
              (is (= 1 @stop-calls) "Adapter :stop retry must execute exactly once")
              (is (empty? ((:faults app)))))))
        (finally
          (.countDown retry-release)
          ((:close! app)))))))

(deftest host-audit-p0-p1-resource-regressions
  (testing "P0-1: indexed store/leases preserve exact multi-lease ordering across acquire and release"
    (let [g0 (-> (res/gate-reserve 0 :quarantine) res/gate-activate)
          [g1 s0] (res/gate-acquire-ext g0)
          [g2 s1] (res/gate-acquire-ext g1)
          [g3 s2] (res/gate-acquire-ext g2)]
      (is (= [0 1 2] [s0 s1 s2]))
      (is (= [0 1 2] (:ext-leases g3)))
      (let [g4 (res/gate-release-ext g3 0 2)
            g5 (res/gate-release-ext g4 0 0)
            g6 (res/gate-release-ext g5 99 1) ;; stale incarnation ignored
            g7 (res/gate-release-ext g6 0 1)]
        (is (= [0 1] (:ext-leases g4)))
        (is (= [1] (:ext-leases g5)))
        (is (= [1] (:ext-leases g6)))
        (is (= [] (:ext-leases g7))))))

  (testing "P0-2: close! keeps executors alive while faulted dependent pins draining provider, then shuts down after resolve-fault!"
    (let [fail-once? (atom true)
          child-adapter {:adapter-version 1
                         :start (fn [_] {:handle :child})
                         :stop (fn [_ _]
                                 (if (compare-and-set! fail-once? true false)
                                   {:confirmed? false :error "child stop failed"}
                                   {:confirmed? true}))}
          rm (res/make-resource-manager {:adapters {:flaky-child child-adapter}
                                         :default-drain-timeout-ms 400})]
      ((:reconcile-commit! rm)
       {:dep/base {:adapter :state-cell :config {:init 1}}
        :dep/child {:adapter :flaky-child :depends-on [:dep/base] :config {}}}
       (fn [] :ok))
      (let [summary ((:close-app! rm) {:drain-timeout-ms 400})]
        (is (= 1 (count (:faults summary))))
        (is (= 1 (count (:draining summary)))
            "Summary must report pinned draining provider")
        (is (false? (.isShutdown ^java.util.concurrent.ExecutorService (:retire-exec rm)))
            "retire-exec must stay open while draining/faulted work remains")
        (is (false? (.isShutdown ^java.util.concurrent.ExecutorService (:stop-exec rm)))
            "stop-exec must stay open while draining/faulted work remains")
        ;; Resolve the faulted child -> releases dep-lease on base -> base drains & closes -> executors shut down!
        (let [fault-inst (:inst (first (:faults summary)))]
          (is (true? (:resolved? ((:resolve-fault! rm) fault-inst :operator-force-ack))))
          (loop [tries 0]
            (when (and (< tries 100)
                       (not (.isShutdown ^java.util.concurrent.ExecutorService (:retire-exec rm))))
              (Thread/sleep 20)
              (recur (inc tries))))
          (is (true? (.isShutdown ^java.util.concurrent.ExecutorService (:retire-exec rm)))
              "retire-exec must shut down once delayed recovery finishes")
          (is (true? (.isShutdown ^java.util.concurrent.ExecutorService (:stop-exec rm)))
              "stop-exec must shut down once delayed recovery finishes")))))

  (testing "P2-3: false exclusive :conflict-key is preserved and detected across distinct resource IDs"
    (let [adapters (res/builtin-adapters)
          norm (res/normalize-effective-spec :ex/a {:adapter :state-cell :overlap :exclusive :conflict-key false} adapters)]
      (is (false? (:conflict-key norm)))
      (let [err (try (res/validate-spec-map!
                       {:ex/a {:adapter :state-cell :overlap :exclusive :conflict-key false}
                        :ex/b {:adapter :state-cell :overlap :exclusive :conflict-key false}}
                       adapters)
                     nil
                     (catch clojure.lang.ExceptionInfo e (ex-data e)))]
        (is (= :duplicate-conflict-key (:reason err)))
        (is (false? (:conflict-key err))))))

  (testing "P1-1: transitive requires-only resource cascade retires dependent resource cleanly"
    (let [{:keys [attach! detach! list-fibers inspect-resources close!]} (cordis/application)]
      (try
        (let [h-a (attach! {:provides {:chain/e1 1}})
              _h-b (attach! {:requires #{:chain/e1} :provides {:chain/e2 2}})
              _h-c (attach! {:requires #{:chain/e2}
                             :resources {:chain/r1 {:adapter :state-cell :config {:init :r1}}}})
              _h-d (attach! {:resources {:chain/r2 {:adapter :state-cell
                                                    :depends-on [:chain/r1]
                                                    :config {:init :r2}}}})]
          (is (= #{:chain/r1 :chain/r2} (set (keys (:current (inspect-resources))))))
          (detach! h-a {:cascade? true})
          (is (empty? (:current (inspect-resources)))
              "Dangling dependent :chain/r2 must be cascaded when transitive provider :chain/r1 deactivates")
          (is (= #{:inactive} (set (map :phase (filter #(some #{:chain/e2} (:provides %)) (list-fibers)))))))
        (finally (close!)))))

  (testing "P1-2: disjoint slot invokes :entry-accepts? linearly (O(N)) and reports canonical base key"
    (let [calls (atom 0)
          whole-calls (atom 0)
          {:keys [register-entrypoint attach! entrypoint-value close!]} (cordis/application)]
      (try
        (register-entrypoint :dj/lin {} {:ownership :disjoint
                                         :accepts? (fn [m] (swap! whole-calls inc) (map? m))
                                         :entry-accepts? (fn [k v] (swap! calls inc) (and (keyword? k) (pos-int? v)))})
        (reset! calls 0)
        (reset! whole-calls 0)
        (doseq [i [1 2 3 4]]
          (attach! {:extends {:dj/lin {:assoc-unique [(keyword (str "k" i)) i]}}}))
        (is (= {:k1 1 :k2 2 :k3 3 :k4 4} (entrypoint-value :dj/lin)))
        (is (= 4 @calls) "entry-accepts? must run once per new entry (4), not quadratically (14)")
        (is (= 4 @whole-calls) "whole-map :accepts? must still run once per layer")
        ;; Canonical base key ordering on multiple invalid base entries
        (let [err (try (register-entrypoint :dj/bad {:z -1 :a -2 :m -3}
                                            {:ownership :disjoint
                                             :entry-accepts? (fn [_ v] (pos-int? v))})
                       nil
                       (catch clojure.lang.ExceptionInfo e (ex-data e)))]
          (is (= :invalid-entry (:reason err)))
          (is (= :a (:key err))))
        (finally (close!)))))

  (testing "Missed 3: :close-pending blocks acquire-single! and resource-value before :closing transition"
    (let [start-entered (CountDownLatch. 1)
          start-release (CountDownLatch. 1)
          slow-start {:adapter-version 1
                      :start (fn [_]
                               (.countDown start-entered)
                               (.await start-release 5 TimeUnit/SECONDS)
                               {:handle :slow})
                      :stop (fn [_ _] {:confirmed? true})}
          rm (res/make-resource-manager {:adapters {:slow-start slow-start}
                                         :default-drain-timeout-ms 500})]
      (try
        ((:reconcile-commit! rm) {:cp/base {:adapter :state-cell :config {:init 1}}} (fn [] :ok))
        (let [tx-fut (future
                       ((:reconcile-commit! rm)
                        {:cp/base {:adapter :state-cell :config {:init 1}}
                         :cp/slow {:adapter :slow-start :config {}}}
                        (fn [] :ok)))]
          (is (.await start-entered 2 TimeUnit/SECONDS))
          (let [close-fut (future ((:close-app! rm) {:drain-timeout-ms 500}))]
            ;; Wait for close-app! to latch :close-pending while tx-fut is active
            (loop [n 0]
              (when (and (< n 100) (not (:close-pending @(:state rm))))
                (Thread/sleep 10)
                (recur (inc n))))
            (is (true? (:close-pending @(:state rm))))
            (is (nil? ((:acquire-single! rm) :cp/base))
                "acquire-single! must reject new leases once :close-pending is latched")
            (is (nil? ((:acquire-inc! rm) 0))
                "acquire-inc! must reject new leases once :close-pending is latched")
            (is (= :app-closing
                   (try ((:resource-value rm) :cp/base)
                        nil
                        (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))))
            (.countDown start-release)
            @tx-fut
            @close-fut))
        (is (= :closed
               (try ((:resource-value rm) :cp/base)
                    nil
                    (catch clojure.lang.ExceptionInfo e (:app-phase (ex-data e)))))
            "Post-close resource-value must report :app-phase :closed, not :close-pending")
        (finally
          (.countDown start-release)
          ((:close-app! rm) {:drain-timeout-ms 500}))))))

(deftest round2-host-review-regressions
  (testing "Legacy unindexed gates populate lease sets from full pre-transition vector"
    (let [g-ext {:incarnation 0 :phase {:tag :open} :ext-leases [0 1] :dep-leases [] :next-seq 2 :stop-claims 0}
          g-ext1 (res/gate-release-ext g-ext 0 0)
          g-ext2 (res/gate-release-ext g-ext1 0 1)]
      (is (= [1] (:ext-leases g-ext1)))
      (is (= [] (:ext-leases g-ext2))))
    (let [g-dep {:incarnation 0 :phase {:tag :open} :ext-leases [] :dep-leases [4 5] :next-seq 0 :stop-claims 0}
          g-dep1 (res/gate-release-dep g-dep 0 4)
          g-dep2 (res/gate-acquire-dep g-dep1 5)]
      (is (= [5] (:dep-leases g-dep1)))
      (is (nil? g-dep2) "Re-acquiring existing dep lease 5 on legacy gate must be rejected, not duplicated")))

  (testing "diff-plan uses first occurrence for duplicate desired resource IDs (matches Lean oracle)"
    (let [s1 (res/normalize-effective-spec :a {:adapter :state-cell :config {:init 1}} (res/builtin-adapters))
          s2 (res/normalize-effective-spec :a {:adapter :state-cell :config {:init 2}} (res/builtin-adapters))
          [r1 i0] (res/reserve-inst res/reconcile-empty :a s1)
          r2 (res/stage-ready r1 i0)
          r3 (res/publish-commit r2 [[:a i0]] 1000)
          dp (res/diff-plan r3 [[:a s1] [:a s2]])
          dp-rev (res/diff-plan r3 [[:a s2] [:a s1]])]
      (is (= :branch-a (:branch dp)))
      (is (= [:a] (:to-keep dp)))
      (is (= [] (:to-stop dp)))
      (is (= [] (:to-start dp)))
      (is (= [] (:to-keep dp-rev)))
      (is (= [:a] (:to-stop dp-rev)))
      (is (= [:a] (:to-start dp-rev)) "Reversed duplicate desired IDs must not emit duplicate :to-start entries")))

  (testing "Cascade active-vs-dormant child fibers: neither false retire nor hidden live dependency"
    ;; Direction 1: dormant child's dependency must NOT retire its healthy active parent
    (let [{:keys [attach! detach-with-report! entrypoint-value close!]} (cordis/application)]
      (try
        (let [h-p (attach! {:resources {:cd1/p {:adapter :state-cell :config {:init 1}}}})
              h-parent (attach! {:provides {:cd1/healthy :alive}
                                 :children [{:requires #{:cd1/missing}
                                             :resources {:cd1/dormant {:adapter :state-cell
                                                                       :depends-on [:cd1/p]
                                                                       :config {:init 2}}}}]})]
          (let [rep (detach-with-report! h-p {:cascade? true})]
            (is (= :alive (entrypoint-value :cd1/healthy))
                "Healthy active parent must stay active when only its dormant child depended on :cd1/p")
            (is (not (some #{h-parent} (:retired-handles rep))))))
        (finally (close!))))
    ;; Direction 2: dormant child redeclaring parent's :q must NOT shadow parent's live dep on :p
    (let [{:keys [attach! detach-with-report! inspect-resources close!]} (cordis/application)]
      (try
        (let [h-p (attach! {:resources {:cd2/p {:adapter :state-cell :config {:init 1}}}})
              h-parent (attach! {:resources {:cd2/q {:adapter :state-cell
                                                     :depends-on [:cd2/p]
                                                     :config {:init :live}}}
                                 :children [{:requires #{:cd2/missing}
                                             :resources {:cd2/q {:adapter :state-cell
                                                                 :config {:init :shadow}}}}]})]
          (is (= #{:cd2/p :cd2/q} (set (keys (:current (inspect-resources))))))
          (let [rep (detach-with-report! h-p {:cascade? true})]
            (is (empty? (:current (inspect-resources)))
                "Parent owning live :cd2/q depending on :cd2/p must be cascaded despite dormant child redeclaring :cd2/q")
            (is (some #{h-parent} (:retired-handles rep)))))
        (finally (close!)))))

  (testing "No-stop adapter fails closed on :adapter-confirmed fault retry"
    (let [no-stop-adapter {:adapter-version 1
                           :start (fn [_]
                                    (throw (ex-info "partial fail without stop handler"
                                                    {:cordis/partial-allocation? true})))}
          rm (res/make-resource-manager {:adapters {:nostop no-stop-adapter}
                                         :default-drain-timeout-ms 150})]
      (try
        (is (thrown? clojure.lang.ExceptionInfo
                     ((:reconcile-commit! rm) {:ns/r {:adapter :nostop :config {}}} (fn [] :ok))))
        (let [inst (:inst (first ((:list-faults rm))))]
          (is (= :missing-adapter-ctx
                 (try ((:resolve-fault! rm) inst :adapter-confirmed)
                      nil
                      (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))))
          (is (true? (:resolved? ((:resolve-fault! rm) inst :operator-force-ack)))))
        (finally
          ((:close-app! rm) {:drain-timeout-ms 200})))))

  (testing "Cascade does not retire healthy live consumer when dormant fiber also declares same resource"
    (let [{:keys [attach! detach-with-report! inspect-resources close!]} (cordis/application)]
      (try
        (let [h-x (attach! {:provides {:cas/x 1}})
              _h-active-p (attach! {:resources {:cas/p {:adapter :state-cell :config {:init :live}}}})
              _h-dormant-p (attach! {:requires #{:cas/x :cas/missing}
                                     :resources {:cas/p {:adapter :state-cell :config {:init :dormant}}}})
              h-consumer (attach! {:resources {:cas/q {:adapter :state-cell
                                                       :depends-on [:cas/p]
                                                       :config {:init :consumer}}}})]
          (is (= #{:cas/p :cas/q} (set (keys (:current (inspect-resources))))))
          (let [rep (detach-with-report! h-x {:cascade? true})]
            (is (= #{:cas/p :cas/q} (set (keys (:current (inspect-resources)))))
                "Healthy consumer :cas/q must stay published when active :cas/p survives")
            (is (not (some #{h-consumer} (:retired-handles rep)))
                "Consumer handle must not be retired")))
        (finally (close!)))))

  (testing "Malformed :depends-on is rejected at descriptor admission"
    (let [{:keys [attach! close!]} (cordis/application)]
      (try
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"depends-on"
                              (attach! {:requires #{:never/present}
                                        :resources {:bad/r {:adapter :state-cell :depends-on 1}}})))
        (finally (close!)))))

  (testing "Operator force-ack cannot race an in-progress adapter retry"
    (let [retry-entered (CountDownLatch. 1)
          retry-release (CountDownLatch. 1)
          calls (atom 0)
          flaky {:adapter-version 1
                 :start (fn [_] {:handle :h})
                 :stop (fn [_ _]
                         (let [n (swap! calls inc)]
                           (if (= 1 n)
                             {:confirmed? false :error "first stop failed"}
                             (do
                               (.countDown retry-entered)
                               (.await retry-release 5 TimeUnit/SECONDS)
                               {:confirmed? true}))))}
          rm (res/make-resource-manager {:adapters {:flaky flaky}
                                         :default-drain-timeout-ms 150})]
      (try
        ((:reconcile-commit! rm) {:race/r {:adapter :flaky :config {}}} (fn [] :ok))
        ((:close-app! rm) {:drain-timeout-ms 200})
        (is (= 1 (count ((:list-faults rm)))))
        (let [fault-inst (:inst (first ((:list-faults rm))))
              retry-fut (future ((:resolve-fault! rm) fault-inst :adapter-confirmed))]
          (is (.await retry-entered 2 TimeUnit/SECONDS))
          (is (= :resolve-in-progress
                 (try ((:resolve-fault! rm) fault-inst :operator-force-ack)
                      nil
                      (catch clojure.lang.ExceptionInfo e (:reason (ex-data e)))))
              "Operator force-ack must reject while adapter retry is in progress")
          (.countDown retry-release)
          (is (true? (:resolved? @retry-fut)))
          (is (= :not-faulted
                 (try ((:resolve-fault! rm) fault-inst :operator-force-ack)
                      nil
                      (catch clojure.lang.ExceptionInfo e (:reason (ex-data e)))))))
        (finally
          (.countDown retry-release)
          ((:close-app! rm) {:drain-timeout-ms 200})))))

  (testing "Non-numeric :stop-timeout-ms does not strand :stopping-in-progress"
    (let [rm (res/make-resource-manager {:default-drain-timeout-ms 150})]
      ((:reconcile-commit! rm) {:str/r {:adapter :state-cell :config {:init 1 :stop-timeout-ms "bad"}}} (fn [] :ok))
      (let [summary ((:close-app! rm) {:drain-timeout-ms 200})]
        (is (= [0] (:closed summary)))
        (is (empty? (:stopping-in-progress summary)))
        (is (empty? (:faults summary))))))

  (testing "Partial-allocation :start throw retains fault and provider pin instead of confirming cleanup"
    (let [partial-adapter {:adapter-version 1
                           :start (fn [_]
                                    (throw (ex-info "partial allocation failed"
                                                    {:cordis/partial-allocation? true})))
                           :stop (fn [_ _] {:confirmed? true})}
          rm (res/make-resource-manager {:adapters {:partial partial-adapter}
                                         :default-drain-timeout-ms 150})]
      (try
        ((:reconcile-commit! rm) {:pa/base {:adapter :state-cell :config {:init 1}}} (fn [] :ok))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"partial allocation failed"
                              ((:reconcile-commit! rm)
                               {:pa/base {:adapter :state-cell :config {:init 1}}
                                :pa/child {:adapter :partial :depends-on [:pa/base] :config {}}}
                               (fn [] :ok))))
        (let [faults ((:list-faults rm))]
          (is (= 1 (count faults)))
          (is (= :stop-unknown (:tag (:phase (first faults)))))
          (let [child-inst (:inst (first faults))]
            ;; Adapter retry without partial-ctx must fail closed with :missing-adapter-ctx
            (is (= :missing-adapter-ctx
                   (try ((:resolve-fault! rm) child-inst :adapter-confirmed)
                        nil
                        (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))))
            ;; Provider base still has dep-lease from faulted child!
            (let [base-rec (first (filter #(= :pa/base (:id %)) (:incarnations ((:inspect-resources rm)))))]
              (is (= [child-inst] (:dep-leases base-rec))))
            ;; Operator force-ack resolves fault and releases provider dep-lease!
            (is (true? (:resolved? ((:resolve-fault! rm) child-inst :operator-force-ack))))
            (let [base-rec (first (filter #(= :pa/base (:id %)) (:incarnations ((:inspect-resources rm)))))]
              (is (empty? (:dep-leases base-rec))))))
        (finally
          ((:close-app! rm) {:drain-timeout-ms 200})))))

  (testing "Periodic task throwing Error untracks cleanly and preserves underlying cancellation status"
    (let [ran (CountDownLatch. 1)
          rm (res/make-resource-manager {:default-drain-timeout-ms 200})]
      (try
        ((:reconcile-commit! rm) {:per/s {:adapter :scheduler :config {:threads 1}}} (fn [] :ok))
        (let [^java.util.concurrent.ScheduledFuture sf
              (:future
                (res/schedule-periodic-leased!
                  rm :per/s 1 50
                  (fn []
                    (.countDown ran)
                    (throw (AssertionError. "periodic boom")))))]
          (is (.await ran 2 TimeUnit/SECONDS))
          ;; Wait for the scheduled future to transition to done after the Error
          (loop [n 0]
            (when (and (< n 100) (not (.isDone sf)))
              (Thread/sleep 10)
              (recur (inc n))))
          (is (true? (.isDone sf)))
          (is (false? (.cancel sf false)))
          (is (false? (.isCancelled sf))))
        (finally
          (let [summary ((:close-app! rm) {:drain-timeout-ms 300})]
            (is (= [0] (:closed summary))))))))

  (testing "Passing wrong resource type to schedule-once-leased! releases lease cleanly"
    (let [rm (res/make-resource-manager {:default-drain-timeout-ms 150})]
      ((:reconcile-commit! rm) {:cell/r {:adapter :state-cell :config {:init 1}}} (fn [] :ok))
      (is (= :invalid-resource-type
             (try (res/submit-leased! rm :cell/r (fn [] :noop))
                  nil
                  (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))))
      (is (= :invalid-resource-type
             (try (res/schedule-once-leased! rm :cell/r 10 (fn [] :noop))
                  nil
                  (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))))
      (is (= :invalid-resource-type
             (try (res/schedule-periodic-leased! rm :cell/r 10 50 (fn [] :noop))
                  nil
                  (catch clojure.lang.ExceptionInfo e (:reason (ex-data e))))))
      (let [summary ((:close-app! rm) {:drain-timeout-ms 200})]
        (is (= [0] (:closed summary)))
        (is (empty? (:ext-leases (first (:incarnations ((:inspect-resources rm)))))))))))

(deftest round2-resources-hardening-regressions
  (testing "Round 2: terminal config pruning preserves inspection fields & historical close summary"
    (let [big-payload (vec (range 100))
          rm (res/make-resource-manager {:default-drain-timeout-ms 200})]
      ((:reconcile-commit! rm)
       {:prune/r {:adapter :state-cell
                  :overlap :exclusive
                  :conflict-key [:prune-k]
                  :config {:init big-payload}}}
       (fn [] :ok))
      (let [summary ((:close-app! rm) {:drain-timeout-ms 300})
            insp ((:inspect-resources rm))
            rec-in-store (second (first (:store (:reconcile @(:state rm)))))]
        (is (= [0] (:closed summary)))
        (is (= :state-cell (:adapter (first (:incarnations insp)))))
        (is (= :exclusive (:overlap (first (:incarnations insp)))))
        (is (= [:prune-k] (:conflict-key (first (:incarnations insp)))))
        (is (nil? (:config (:spec rec-in-store)))
            "Heavyweight :config should be pruned once incarnation reaches terminal :closed"))))

  (testing "Round 2: pool adapters reject invalid supplied :stop-timeout-ms before pool allocation"
    (let [rm (res/make-resource-manager {:default-drain-timeout-ms 200})]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"stop-timeout-ms"
            ((:reconcile-commit! rm)
             {:ex/bad-to {:adapter :executor :config {:stop-timeout-ms "not-a-num"}}}
             (fn [] :ok))))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"stop-timeout-ms"
            ((:reconcile-commit! rm)
             {:sc/bad-to {:adapter :scheduler :config {:stop-timeout-ms -5}}}
             (fn [] :ok))))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"stop-timeout-ms"
            ((:reconcile-commit! rm)
             {:ex/nil-to {:adapter :executor :config {:stop-timeout-ms nil}}}
             (fn [] :ok)))
          "Explicitly supplied :stop-timeout-ms nil must be rejected")
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"stop-timeout-ms"
            ((:reconcile-commit! rm)
             {:ex/neg-dec {:adapter :executor :config {:stop-timeout-ms -1E-1000M}}}
             (fn [] :ok)))
          "Negative BigDecimal rounding to -0.0 double must be rejected")
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"drain-timeout-ms"
            ((:reconcile-commit! rm)
             {:sc/neg-drain {:adapter :state-cell :drain-timeout-ms -1E-1000M :config {}}}
             (fn [] :ok)))
          "Negative BigDecimal :drain-timeout-ms must be rejected")
      (is (empty? (:incarnations ((:inspect-resources rm))))
          "Invalid pool config must be rejected before reserving or constructing any pool")
      ((:close-app! rm) {:drain-timeout-ms 200})))

  (testing "Round 2: topo-sort-start discriminates first-occurrence duplicate definition"
    ;; If first :a (deps [:b]) wins -> [:b :a :c]; if second :a (deps [:c]) wins -> [:b :c :a].
    (let [desired [[:a {:dep-set [:b]}]
                   [:b {:dep-set []}]
                   [:c {:dep-set [:b]}]
                   [:a {:dep-set [:c]}]]]
      (is (= [:b :a :c] (res/topo-sort-start desired [:a :b :c])))))

  (testing "Round 2: coherent settlement snapshot stays false while timed-out stop body still runs after force-ack"
    (let [entered (CountDownLatch. 1)
          release (CountDownLatch. 1)
          settled-calls (atom 0)
          slow-adapter {:adapter-version 1
                        :start (fn [{:keys [inst]}] {:handle inst})
                        :stop (fn [_ _]
                                (.countDown entered)
                                ;; Ignore interrupt so the stop body stays active past timeout!
                                (let [deadline (+ (System/nanoTime) (.toNanos TimeUnit/SECONDS 5))]
                                  (loop []
                                    (let [rem-ns (- deadline (System/nanoTime))]
                                      (when (and (pos? rem-ns) (pos? (.getCount release)))
                                        (try (.await release rem-ns TimeUnit/NANOSECONDS)
                                             (catch InterruptedException _))
                                        (recur)))))
                                {:confirmed? true})}
          rm (res/make-resource-manager {:adapters {:slow slow-adapter}
                                         :default-drain-timeout-ms 50
                                         :on-drain-settled! #(swap! settled-calls inc)})]
      (try
        ((:reconcile-commit! rm) {:s/r {:adapter :slow :drain-timeout-ms 50 :config {:stop-timeout-ms 50}}} (fn [] :ok))
        ((:reconcile-commit! rm) {} (fn [] :ok))
        (is (.await entered 3 TimeUnit/SECONDS))
        ;; Wait for stop timeout to record :stop-unknown fault while stop body is still blocked on `release`.
        (loop [tries 80]
          (when (and (pos? tries) (empty? ((:list-faults rm))))
            (Thread/sleep 40)
            (recur (dec tries))))
        (is (= 1 (count ((:list-faults rm)))))
        ((:resolve-fault! rm) (:inst (first ((:list-faults rm)))) :operator-force-ack)
        ;; Retiring set is now empty, but stop body is STILL running -> settled? MUST be false!
        (is (false? ((:settled? rm)))
            "Settlement must remain false while stop task body is still executing")
        (.countDown release)
        (loop [tries 80]
          (when (and (pos? tries) (not ((:settled? rm))))
            (Thread/sleep 20)
            (recur (dec tries))))
        (is (true? ((:settled? rm))))
        (is (pos? @settled-calls))
        (finally
          (.countDown release)
          ((:close-app! rm) {:drain-timeout-ms 300})))))

  (testing "Round 2: untagged and :cordis/partial-ctx-only :start throws retain fault and provider pin"
    (doseq [[label throw-fn expect-retry?]
            [[:untagged #(throw (ex-info "untagged boom" {:reason :boom})) false]
             [:partial-ctx-only #(throw (ex-info "partial ctx boom" {:cordis/partial-ctx {:handle :partial-h}})) true]]]
      (let [retried (atom 0)
            adapter {:adapter-version 1
                     :start (fn [{:keys [config inst]}]
                              (when (:fail? config) (throw-fn))
                              {:handle inst})
                     :stop (fn [{:keys [handle]} _]
                             (when (= :partial-h handle) (swap! retried inc))
                             {:confirmed? true})}
            rm (res/make-resource-manager {:adapters {:a adapter} :default-drain-timeout-ms 200})]
        (try
          (is (thrown? clojure.lang.ExceptionInfo
                ((:reconcile-commit! rm)
                 {:prov {:adapter :a :config {}}
                  :child {:adapter :a :depends-on [:prov] :config {:fail? true}}}
                 (fn [] :ok)))
              (str "Expected start throw for " label))
          (let [faults ((:list-faults rm))
                insp ((:inspect-resources rm))
                prov-rec (first (filter #(= :prov (:id %)) (:incarnations insp)))]
            (is (= 1 (count faults)) (str "Fault must be retained for " label))
            (is (= :stop-unknown (:tag (:phase (first faults)))))
            (is (not= :closed (:tag (:phase prov-rec)))
                (str "Provider must remain pinned while child fault is unresolved for " label))
            (if expect-retry?
              (do
                ((:resolve-fault! rm) (:inst (first faults)) :adapter-confirmed)
                (is (= 1 @retried)))
              ((:resolve-fault! rm) (:inst (first faults)) :operator-force-ack)))
          (finally
            ((:close-app! rm) {:drain-timeout-ms 300}))))))

  (testing "Round 2: publish-commit, withdraw-for-close-or-exclusive, and diff-plan match Lean guards"
    (let [spec-p {:owner :host :adapter :state-cell :adapter-version 1 :callback-version 1
                  :config {} :dep-set [] :overlap :overlap-allowed :conflict-key nil
                  :timeout-policy :quarantine :drain-timeout-ms 100}
          spec-c (assoc spec-p :dep-set [:p])
          [st0 ip] (res/reserve-inst res/reconcile-empty :p spec-p)
          st1 (res/stage-ready st0 ip)
          [st2 ic] (res/reserve-inst st1 :c spec-c)
          st3 (res/bind-dep st2 ic :p ip)
          st4 (res/stage-ready st3 ic)]
      (is (nil? (res/publish-commit st4 [[:c ic]] 1000))
          "publish-commit must reject publishing child without its bound provider")
      (let [st-pub (res/publish-commit st4 [[:p ip] [:c ic]] 1000)]
        (is (some? st-pub))
        (is (nil? (res/withdraw-for-close-or-exclusive st-pub [:c] 1000))
            "withdraw-for-close-or-exclusive must reject keeping child while withdrawing provider")))
    ;; Pure diff-plan collects conflict-key even on :overlap-allowed effective specs (matching Lean Reconcile.directBlockers)
    (let [spec-live {:owner :host :adapter :state-cell :adapter-version 1 :callback-version 1
                     :config {} :dep-set [] :overlap :exclusive :conflict-key :K
                     :timeout-policy :quarantine :drain-timeout-ms 100}
          [st0 i0] (res/reserve-inst res/reconcile-empty :a spec-live)
          st1 (res/publish-commit (res/stage-ready st0 i0) [[:a i0]] 1000)
          desired-overlap [[:a (assoc spec-live :overlap :overlap-allowed :config {:v 2})]]
          dp (res/diff-plan st1 desired-overlap)]
      (is (= :branch-b (:branch dp)))
      (is (= [i0] (:direct-blockers dp)))))

  (testing "Round 2: close-app! propagates on-withdraw! failure to primary and subsequent closers"
    (let [rm (res/make-resource-manager {:default-drain-timeout-ms 200})]
      ((:reconcile-commit! rm) {:c/r {:adapter :state-cell :config {:init 1}}} (fn [] :ok))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"withdraw boom"
            ((:close-app! rm) {:drain-timeout-ms 200
                               :on-withdraw! #(throw (ex-info "withdraw boom" {:reason :boom}))})))
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"withdraw boom"
            ((:close-app! rm) {:drain-timeout-ms 200}))
          "Subsequent closer must observe the recorded withdrawal failure")))

  (testing "Round 2: Branch B post-withdrawal publish failure enters :degraded instead of :transitioning"
    (let [rm (res/make-resource-manager {:default-drain-timeout-ms 200})]
      (try
        ((:reconcile-commit! rm)
         {:ex/a {:adapter :state-cell :overlap :exclusive :conflict-key [:k] :config {:init 1}}}
         (fn [] :ok))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"publish callback boom"
              ((:reconcile-commit! rm)
               {:ex/a {:adapter :state-cell :overlap :exclusive :conflict-key [:k] :config {:init 2}}}
               (fn [] (throw (ex-info "publish callback boom" {:reason :pub-boom}))))))
        (let [insp ((:inspect-resources rm))]
          (is (= :degraded (:tag (:status insp)))
              "Post-withdrawal publish failure must leave manager :degraded, not stuck :transitioning")
          (is (nil? (:active-tx @(:state rm)))))
        (finally
          ((:close-app! rm) {:drain-timeout-ms 200})))))

  (testing "Round 2: huge close drain-timeout-ms does not overflow Long/MAX_VALUE"
    (let [rm (res/make-resource-manager {:default-drain-timeout-ms 200})]
      ((:reconcile-commit! rm) {:big/r {:adapter :state-cell :config {:init 1}}} (fn [] :ok))
      (let [summary ((:close-app! rm) {:drain-timeout-ms 10000000000000})]
        (is (= [0] (:closed summary)))
        (is (empty? (:draining summary)))
        (is (empty? (:faults summary))))))

  (testing "Round 2: Branch B exception during post-withdrawal drain wait marks :degraded"
    (let [rm (res/make-resource-manager {:default-drain-timeout-ms 200})]
      (try
        ((:reconcile-commit! rm)
         {:ex/a {:adapter :state-cell :overlap :exclusive :conflict-key [:k] :config {:init 1}}}
         (fn [] :ok))
        (with-redefs [cordis.resources/wait-until-closed!
                      (fn [_ _ _] (throw (ex-info "drain wait exploded" {:reason :wait-boom})))]
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"drain wait exploded"
                ((:reconcile-commit! rm)
                 {:ex/a {:adapter :state-cell :overlap :exclusive :conflict-key [:k] :config {:init 2}}}
                 (fn [] :ok)))))
        (let [insp ((:inspect-resources rm))]
          (is (= :degraded (:tag (:status insp)))
              "Exception during Branch B drain wait must mark manager :degraded, not :transitioning")
          (is (nil? (:active-tx @(:state rm)))))
        (finally
          ((:close-app! rm) {:drain-timeout-ms 200})))))

  (testing "Round 2: state observer throwing immediately after :stopping claim does not strand incarnation"
    (let [rm (res/make-resource-manager {:default-drain-timeout-ms 200})
          fired? (atom false)]
      (try
        ((:reconcile-commit! rm) {:w/r {:adapter :state-cell :config {:init 1}}} (fn [] :ok))
        (add-watch (:state rm) ::throw-on-stopping
                   (fn [_ _ _ new-st]
                     (when (and (not @fired?)
                                (= :stopping (some-> (second (first (:store (:reconcile new-st))))
                                                     :gate :phase :tag)))
                       (reset! fired? true)
                       (throw (ex-info "watch boom after claim" {:reason :watch-boom})))))
        ((:reconcile-commit! rm) {} (fn [] :ok))
        (loop [tries 50]
          (when (and (pos? tries) (empty? ((:list-faults rm))))
            (Thread/sleep 20)
            (recur (dec tries))))
        (remove-watch (:state rm) ::throw-on-stopping)
        (let [faults ((:list-faults rm))]
          (is (= 1 (count faults))
              "Claim failure must transition incarnation to :stop-unknown fault instead of stranding :stopping")
          (is (= :stop-unknown (:tag (:phase (first faults)))))
          ((:resolve-fault! rm) (:inst (first faults)) :operator-force-ack))
        (finally
          (remove-watch (:state rm) ::throw-on-stopping)
          ((:close-app! rm) {:drain-timeout-ms 200})))))

  (testing "Round 2: Branch B throwing state watch during withdrawal and degradation still drains withdrawn incarnation"
    (let [rm (res/make-resource-manager {:default-drain-timeout-ms 200})
          fired-trans? (atom false)
          fired-deg? (atom false)]
      (try
        ((:reconcile-commit! rm)
         {:ex/w {:adapter :state-cell :overlap :exclusive :conflict-key [:kw] :config {:init 1}}}
         (fn [] :ok))
        (add-watch (:state rm) ::throw-on-transitioning
                   (fn [_ _ _ new-st]
                     (when (and (not @fired-trans?) (= :transitioning (:tag (:status new-st))))
                       (reset! fired-trans? true)
                       (throw (ex-info "watch boom on withdrawal" {:reason :withdraw-watch-boom})))
                     (when (and (not @fired-deg?) (= :degraded (:tag (:status new-st))))
                       (reset! fired-deg? true)
                       (throw (ex-info "watch boom on degraded" {:reason :degraded-watch-boom})))))
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"watch boom on degraded"
              ((:reconcile-commit! rm)
               {:ex/w {:adapter :state-cell :overlap :exclusive :conflict-key [:kw] :config {:init 2}}}
               (fn [] :ok))))
        (let [insp ((:inspect-resources rm))]
          (is (= :degraded (:tag (:status insp)))
              "Throwing watch on Branch B withdrawal must transition manager to :degraded, not :transitioning")
          (is (nil? (:active-tx @(:state rm)))))
        ;; Withdrawn incarnation 0 MUST have its drain driver scheduled and complete stop even if BOTH watches threw!
        (loop [tries 60]
          (when (and (pos? tries)
                     (not= :closed (some-> (@#'res/store-lookup (:reconcile @(:state rm)) 0) :gate :phase :tag)))
            (Thread/sleep 20)
            (recur (dec tries))))
        (is (= :closed (some-> (@#'res/store-lookup (:reconcile @(:state rm)) 0) :gate :phase :tag))
            "Withdrawn incarnation must still be driven to :closed even when both withdrawal and degraded watches throw")
        (finally
          (remove-watch (:state rm) ::throw-on-transitioning)
          ((:close-app! rm) {:drain-timeout-ms 200})))))

  (testing "Round 2: swap-state-locked! keeps settlement coherent across reentrant and throwing watches"
    ;; Case A: reentrant watch retires a second resource while first resource confirms close
    (let [b-stop-gate (CountDownLatch. 1)
          gated-adapter {:adapter-version 1
                         :start (fn [{:keys [inst]}] {:handle inst})
                         :stop (fn [{:keys [handle]} _]
                                 (when (= 1 handle)
                                   (.await b-stop-gate 3 TimeUnit/SECONDS))
                                 {:confirmed? true})}
          rm (res/make-resource-manager {:adapters {:g gated-adapter} :default-drain-timeout-ms 500})
          reentered? (atom false)]
      (try
        ((:reconcile-commit! rm) {:a {:adapter :g :config {}}
                                  :b {:adapter :g :config {}}}
         (fn [] :ok))
        (add-watch (:state rm) ::reenter-on-close
                   (fn [_ _ _ new-st]
                     (when (and (not @reentered?)
                                (= :closed (some-> (@#'res/store-lookup (:reconcile new-st) 0) :gate :phase :tag)))
                       (reset! reentered? true)
                       ;; Re-enter manager lock synchronously and withdraw :b (inst 1) into :draining!
                       (let [r' (res/withdraw-for-close-or-exclusive (:reconcile new-st) [] (+ (System/currentTimeMillis) 5000))]
                         (swap! (:state rm) assoc :reconcile r')))))
        ((:reconcile-commit! rm) {:b {:adapter :g :config {}}} (fn [] :ok))
        (loop [tries 50]
          (when (and (pos? tries) (not @reentered?))
            (Thread/sleep 20)
            (recur (dec tries))))
        (remove-watch (:state rm) ::reenter-on-close)
        (is (true? @reentered?))
        (is (seq (:retiring-insts (:reconcile @(:state rm)))))
        (is (false? ((:settled? rm)))
            "Outer swap-state-locked! must not overwrite :retiring? to false after reentrant withdrawal")
        (finally
          (remove-watch (:state rm) ::reenter-on-close)
          (.countDown b-stop-gate)
          ((:close-app! rm) {:drain-timeout-ms 500}))))
    ;; Case B: throwing terminal watch still updates settlement :retiring? to false AND fires on-drain-settled!
    (let [settled-notified (atom 0)
          rm (res/make-resource-manager {:default-drain-timeout-ms 200
                                         :on-drain-settled! #(swap! settled-notified inc)})
          threw? (atom false)]
      (try
        ((:reconcile-commit! rm) {:t/r {:adapter :state-cell :config {:init 1}}} (fn [] :ok))
        (add-watch (:state rm) ::throw-on-closed
                   (fn [_ _ _ new-st]
                     (when (and (not @threw?)
                                (= :closed (some-> (@#'res/store-lookup (:reconcile new-st) 0) :gate :phase :tag)))
                       (reset! threw? true)
                       (throw (ex-info "terminal watch boom" {:reason :term-boom})))))
        ((:reconcile-commit! rm) {} (fn [] :ok))
        (loop [tries 50]
          (when (and (pos? tries) (not @threw?))
            (Thread/sleep 20)
            (recur (dec tries))))
        (remove-watch (:state rm) ::throw-on-closed)
        (is (true? @threw?))
        (is (= :closed (some-> (@#'res/store-lookup (:reconcile @(:state rm)) 0) :gate :phase :tag)))
        (loop [tries 50]
          (when (and (pos? tries) (or (not ((:settled? rm))) (zero? @settled-notified)))
            (Thread/sleep 20)
            (recur (dec tries))))
        (is (true? ((:settled? rm)))
            "Throwing terminal watch must not leave settlement stuck at false after last gate closes")
        (is (pos? @settled-notified)
            "Throwing terminal watch must still fire on-drain-settled! outside lock")
        (finally
          (remove-watch (:state rm) ::throw-on-closed)
          ((:close-app! rm) {:drain-timeout-ms 200}))))
    ;; Case C: throwing watch during resolve-fault! still schedules dependent drain drivers, notifies settlement, and shuts down executors
    (let [settled-notified (atom 0)
          fail-stop-adapter {:adapter-version 1
                             :start (fn [{:keys [inst]}] {:handle inst})
                             :stop (fn [{:keys [handle]} _]
                                     (if (= 1 handle)
                                       {:confirmed? false :error "child-stop-boom"}
                                       {:confirmed? true}))}
          rm (res/make-resource-manager {:adapters {:fs fail-stop-adapter}
                                         :default-drain-timeout-ms 100
                                         :on-drain-settled! #(swap! settled-notified inc)})
          threw? (atom false)]
      (try
        ((:reconcile-commit! rm)
         {:prov {:adapter :fs :config {}}
          :child {:adapter :fs :depends-on [:prov] :config {}}}
         (fn [] :ok))
        ;; Close app: child fails stop (:stop-failed), provider waits (:quarantined)
        ((:close-app! rm) {:drain-timeout-ms 150})
        (is (= 1 (count ((:list-faults rm)))))
        (let [child-inst (:inst (first ((:list-faults rm))))]
          (add-watch (:state rm) ::throw-on-fault-resolve
                     (fn [_ _ _ new-st]
                       (when (and (not @threw?)
                                  (= :closed (some-> (@#'res/store-lookup (:reconcile new-st) child-inst) :gate :phase :tag)))
                         (reset! threw? true)
                         (throw (ex-info "watch boom on fault resolve" {:reason :fault-watch-boom})))))
          (is (thrown-with-msg? clojure.lang.ExceptionInfo #"watch boom on fault resolve"
                ((:resolve-fault! rm) child-inst :operator-force-ack)))
          (remove-watch (:state rm) ::throw-on-fault-resolve)
          ;; Provider (inst 0) must still be driven to :closed, settled? true, executors shut down!
          (loop [tries 60]
            (when (and (pos? tries)
                       (or (not ((:settled? rm)))
                           (not (.isShutdown ^java.util.concurrent.ExecutorService (:retire-exec rm)))
                           (zero? @settled-notified)))
              (Thread/sleep 20)
              (recur (dec tries))))
          (is (= :closed (some-> (@#'res/store-lookup (:reconcile @(:state rm)) 0) :gate :phase :tag))
              "Dependent provider must be driven to :closed even when terminal watch throws in resolve-fault!")
          (is (true? ((:settled? rm))))
          (is (pos? @settled-notified))
          (is (.isShutdown ^java.util.concurrent.ExecutorService (:retire-exec rm)))
          (is (.isShutdown ^java.util.concurrent.ExecutorService (:stop-exec rm))))
        (finally
          (remove-watch (:state rm) ::throw-on-fault-resolve)
          ((:close-app! rm) {:drain-timeout-ms 200}))))))

(defn -main [& _]
  (let [{:keys [fail error]} (run-tests 'cordis-resources-test)]
    (shutdown-agents)
    (when (pos? (+ fail error)) (System/exit 1))))
