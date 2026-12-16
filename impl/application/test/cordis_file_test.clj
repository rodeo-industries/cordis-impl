(ns cordis-file-test
  (:require [clojure.edn :as edn]
            [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.test :refer [deftest is testing use-fixtures]]
            [cordis :as cordis]
            [cordis.core :as core]
            [cordis.main :as main]
            [cordis.plugin-files :as files])
  (:import [java.net URI]
           [java.nio.charset StandardCharsets]
           [java.nio.file FileSystem FileSystems Files OpenOption Path]
           [java.nio.file.attribute FileAttribute]))

(def ^:dynamic *plugin-dir* nil)
(def ^:dynamic *event!* (fn [_]))

(use-fixtures :each
  (fn [run]
    (let [dir (.toFile (Files/createTempDirectory "cordis-plugins-" (make-array FileAttribute 0)))]
      (try (binding [*plugin-dir* dir] (run))
           (finally (doseq [file (reverse (file-seq dir))] (io/delete-file file)))))))

(defn- write-plugin! [relative & forms]
  (let [file (io/file *plugin-dir* relative)]
    (io/make-parents file)
    (spit file (str/join "\n" (map pr-str forms)) :encoding "UTF-8")
    file))

(defn- application [] (cordis/application {:plugin-path [*plugin-dir*]}))

(deftest startup-registers-the-plugin-before-invoking-the-runner
  (let [id "cordis/plugins/hello"
        calls (atom [])]
    (write-plugin! "hello.clj"
      '{:target :app/run
        :install (fn [register] (register :hello/greeting "Hello"))
        :transform (fn [run]
                     (fn [{:keys [args entrypoint-value] :as context}]
                       (cordis-file-test/*event!* [(entrypoint-value :hello/greeting) args (vector? args)])
                       (+ 7 (run context))))})
    (binding [*event!* #(swap! calls conj %)]
      (is (= 7 (main/run (application) id '("Ada" "--quiet"))))
      (is (= [["Hello" ["Ada" "--quiet"] true]] @calls)))))

(deftest startup-rejects-an-unknown-target
  (write-plugin! "wrong-target.clj" '{:target :missing :transform identity})
  (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Unknown entrypoint"
        (main/run (application) "cordis/plugins/wrong-target" []))))

(deftest startup-plugin-registers-explicit-plugins-in-order
  (let [test-dir (.getParentFile (io/file (io/resource "cordis_file_test.clj")))
        shipped-plugins (io/file test-dir "../plugins")
        app (cordis/application {:plugin-path [shipped-plugins *plugin-dir*]})
        calls (atom [])]
    (write-plugin! "first.clj"
      '{:target :app/run
        :install (fn [register] (register :startup/value 10))
        :transform (fn [run]
                     (fn [{:keys [args entrypoint-value] :as context}]
                       (cordis-file-test/*event!* [args (entrypoint-value :startup/value)])
                       (+ 7 (run context))))})
    (write-plugin! "second.clj" '{:target :startup/value :transform inc})
    (binding [*event!* #(swap! calls conj %)]
      (is (= 7 (main/run app "cordis/plugins/startup"
                         ["cordis/plugins/first" "--plugins-fd" "2147483647"
                          "cordis/plugins/second" "--" "Ada" "--quiet"])))
      (is (= [[["Ada" "--quiet"] 11]] @calls)))))

(deftest plugin-path-preserves-the-filesystem-of-a-path
  (let [open-archive (fn [name]
                       (let [uri (URI/create (str "jar:" (.toURI (io/file *plugin-dir* name))))]
                         (FileSystems/newFileSystem uri {"create" "true"})))
        write! (fn [^Path root ^String code]
                 (Files/write (.resolve root "score.clj") (.getBytes code StandardCharsets/UTF_8)
                              (make-array OpenOption 0)))]
    (with-open [^FileSystem first-fs (open-archive "first.zip")
                ^FileSystem second-fs (open-archive "second.zip")]
      (let [first-root (first (.getRootDirectories first-fs))
            second-root (first (.getRootDirectories second-fs))
            {:keys [register-entrypoint load-plugin attach! reload-plugin! entrypoint-value]}
            (cordis/application {:plugin-path [first-root second-root]})
            id "cordis/plugins/score"]
        (register-entrypoint :score 10)
        (write! second-root "{:target :score :transform inc}")
        (attach! (load-plugin id))
        (is (= 11 (entrypoint-value :score)))
        ;; Both canonical paths print as /score.clj.
        (write! first-root "{:target :score :transform dec}")
        (is (= 9 ((:transform (load-plugin id)) 10)))
        (reload-plugin! id)
        (is (= 9 (entrypoint-value :score)))))))

(deftest nested-reload-is-rejected-before-file-lookup
  (let [{:keys [register-entrypoint attach! reload-plugin!]} (cordis/application)]
    (register-entrypoint :root 0)
    (with-redefs [files/environment-path #(throw (AssertionError. "Unexpected file lookup"))]
      (attach! {:target :root :transform inc
                :install (fn [_]
                           (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Nested application edit"
                                 (reload-plugin! "cordis/plugins/missing"))))}))))

(deftest reload-reports-message-less-plugin-errors
  (let [{:keys [register-entrypoint register-plugin! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/silent"]
    (register-entrypoint :score 10)
    (write-plugin! "silent.clj" '{:target :score :transform inc})
    (register-plugin! id)
    (doseq [[form error-type] [['(AssertionError.) AssertionError] ['(LinkageError.) LinkageError]]]
      (write-plugin! "silent.clj" {:target :score :transform (list 'fn ['_] (list 'throw form))})
      (let [failure (try (reload-plugin! id) nil (catch clojure.lang.ExceptionInfo e e))]
        (is (= (str "Could not reload " id ". " (.getSimpleName error-type)) (ex-message failure)))
        (is (= error-type (some-> failure ex-cause class)))
        (is (= 11 (entrypoint-value :score)))))))

(deftest lazy-loading-and-isolated-generations
  (let [id "cordis/plugins/vendor/ui/theme"
        path "vendor/ui/theme.clj"
        events (atom [])]
    (write-plugin! "unused.clj" '(throw (ex-info "Unrequested plugin ran" {})))
    (write-plugin! path '(cordis-file-test/*event!* :load)
                   '(defn adjust [size] (+ size 2))
                   '{:target :ui/size :transform (fn [size] (adjust size))
                     :install (fn [_] (cordis-file-test/*event!* :install))})
    (binding [*event!* #(swap! events conj %)]
      (let [{:keys [load-plugin reload-plugin! list-entrypoints]} (application)]
        (is (empty? @events))
        (let [requests (doall (repeatedly 6 #(future (load-plugin id))))
              original (deref (first requests) 5000 :timeout)]
          (is (every? #(identical? original (deref % 5000 :timeout)) requests))
          (is (= [:load] @events))
          (is (= [] (list-entrypoints)))
          (is (= 12 ((:transform original) 10)))
          (write-plugin! path '(defn adjust [size] (* size 3))
                         '{:target :new-target :transform (fn [size] (adjust size))})
          (is (identical? original (load-plugin id)))
          (let [updated (reload-plugin! id)]
            (is (identical? updated (load-plugin id)))
            (is (= 30 ((:transform updated) 10)))
            (write-plugin! path '(defn adjust [_] :broken) '(throw (ex-info "Failed evaluation" {})))
            (is (thrown? Exception (reload-plugin! id)))
            (is (identical? updated (load-plugin id)))
            (is (= [12 30] (mapv #((:transform %) 10) [original updated])))))))))

(deftest live-callables-keep-their-generation
  (let [{:keys [register-entrypoint load-plugin reload-plugin! attach! entrypoint-value]} (application)
        id "cordis/plugins/greeting"
        write-greeting! (fn [helper]
                          (write-plugin! "greeting.clj" '(require '[clojure.string :as text]) helper
                            '{:target :greet
                              :transform (fn [greet] (fn [name] (decorate (greet name))))}))]
    (register-entrypoint :greet #(str "Hi " %))
    (write-greeting! '(defn decorate [greeting] (text/upper-case greeting)))
    (attach! (load-plugin id))
    (let [first-greeting (entrypoint-value :greet)]
      (write-greeting! '(defn decorate [greeting] (text/lower-case greeting)))
      (reload-plugin! id)
      (is (= "hi sam" ((entrypoint-value :greet) "Sam")))
      (is (= "HI SAM" (first-greeting "Sam"))))))

(deftest lookup-precedes-cache-and-reload-follows-the-id
  (let [a (io/file *plugin-dir* "A") b (io/file *plugin-dir* "B")
        id "cordis/plugins/vendor/search"
        dirs (atom [a b])]
    (write-plugin! "B/vendor/search.clj" '{:target :score :transform inc})
    (with-redefs [files/environment-path #(deref dirs)]
      (let [{:keys [load-plugin reload-plugin! register-entrypoint attach! detach!
                    inspect-entrypoint entrypoint-value list-plugins]} (cordis/application)
            other (cordis/application {:plugin-path [(.toPath b) (str a)]})
            from-b (load-plugin id)
            other-from-b ((:load-plugin other) id)]
        (is (thrown? Exception ((:load-plugin (cordis/application {:plugin-path []})) id)))
        (is (not (identical? from-b other-from-b)))
        (register-entrypoint :score 1)
        ((:register-entrypoint other) :score 1)
        ((:attach! other) other-from-b)
        (let [first-handle (attach! from-b)
              between (attach! {:target :score :transform #(* % 10)})]
          (write-plugin! "A/vendor/search.clj" '(throw (ex-info "Broken first match" {})))
          (is (thrown? Exception (load-plugin id)))
          (is (= 20 (entrypoint-value :score)))
          (let [file-a (write-plugin! "A/vendor/search.clj" '{:target :score :transform #(* % 3)})
                from-a (load-plugin id)
                last-handle (attach! from-a)]
            (is (not (identical? from-a from-b)))
            (is (= 60 (entrypoint-value :score)))
            (reset! dirs [b a])
            (let [handle (attach! {:install (fn [_] (is (identical? from-b (load-plugin id))))})]
              (detach! handle))
            (is (identical? from-b (load-plugin id)))
            (is (= (str (.getCanonicalFile (io/file b "vendor/search.clj"))) (:file (first (list-plugins)))))
            (reset! dirs [a b])
            (write-plugin! "A/vendor/search.clj" '{:target :score :transform #(+ % 5)})
            (is (identical? from-a (load-plugin id)))
            (reload-plugin! id)
            (is (= 65 (entrypoint-value :score)))
            (is (= [first-handle between last-handle] (:attachments (inspect-entrypoint :score))))
            (is (= 2 ((:entrypoint-value other) :score)))
            (is (identical? other-from-b ((:load-plugin other) id)))
            (io/delete-file file-a)
            (is (identical? from-b (load-plugin id)))
            (detach! first-handle)
            (is (= 15 (entrypoint-value :score)))
            (detach! between)
            (detach! last-handle)
            (is (= 1 (entrypoint-value :score)))))))))

(deftest loading-errors-and-recovery
  (let [{:keys [load-plugin]} (application)
        id "cordis/plugins/retry"]
    (doseq [invalid [nil :bad "retry" "cordis/plugins/" "cordis/plugins//retry"
                     "cordis/plugins/a//retry" "cordis/plugins/a/../retry" "cordis/plugins/./retry"
                     "cordis/plugins/retry/"]]
      (is (thrown? clojure.lang.ExceptionInfo (load-plugin invalid))))
    (is (thrown? clojure.lang.ExceptionInfo (load-plugin id)))
    (doseq [invalid [nil '(list 1) '{:target :x} '{:target "x" :transform inc}
                     '{:target :x :transform 2} '{:target :x :transform inc :install false}
                     '{:target :x :transform inc :extra 1}]]
      (let [generation (atom nil)
            file (write-plugin! "retry.clj" '(cordis-file-test/*event!* (ns-name *ns*)) invalid)
            failure (binding [*event!* #(reset! generation %)]
                      (try (load-plugin id) nil (catch clojure.lang.ExceptionInfo e e)))]
        (is (= {:plugin-id id :file (.getCanonicalPath file)}
               (select-keys (ex-data failure) [:plugin-id :file])))
        (is (nil? (find-ns @generation)))))
    (write-plugin! "retry.clj" '{:target :x :transform inc})
    (is (= 8 ((:transform (load-plugin id)) 7)))
    (doseq [path ["plugins" nil [:bad]]]
      (is (thrown? clojure.lang.ExceptionInfo (cordis/application {:plugin-path path}))))))

(deftest reload-reconciles-owned-entrypoints
  (let [{:keys [register-entrypoint load-plugin reload-plugin! attach! detach! entrypoint-value
                inspect-entrypoint list-entrypoints]} (application)
        id "cordis/plugins/search"
        child-installs (atom 0)]
    (register-entrypoint :search/find identity)
    (write-plugin! "search.clj"
      '{:target :search/find :transform identity
        :install (fn [reg] (reg :search/limit 10 {:accepts? pos-int? :allow-constraint-rewrite true})
                           (reg :search/old nil))})
    (let [owner (attach! (load-plugin id))
          double-limit (attach! {:target :search/limit :transform #(* % 2) :replace-accepts? even?
                                 :install (fn [reg] (swap! child-installs inc) (reg :search/nested true))})]
      (is (= 20 (entrypoint-value :search/limit)))
      (write-plugin! "search.clj"
        '{:target :search/find :transform identity
          :install (fn [reg] (reg :search/new false)
                             (reg :search/limit 25 {:accepts? integer? :allow-constraint-rewrite true}))})
      (reload-plugin! id)
      (let [limit (inspect-entrypoint :search/limit)]
        (is (= 25 (:base limit)))
        (is (= 50 (entrypoint-value :search/limit)))
        (is (identical? integer? (get-in limit [:options :accepts?])))
        (is (identical? even? (get-in limit [:effective-options :accepts?])))
        (is (identical? owner (:owner limit)))
        (is (= [double-limit] (:attachments limit))))
      (is (identical? owner (:owner (inspect-entrypoint :search/new))))
      (is (false? (entrypoint-value :search/new)))
      (is (identical? double-limit (:owner (inspect-entrypoint :search/nested))))
      (is (= 1 @child-installs))
      (is (thrown? Exception (entrypoint-value :search/old)))
      (is (thrown? Exception (detach! owner)))
      (detach! double-limit)
      (is (= 25 (entrypoint-value :search/limit)))
      (write-plugin! "search.clj" '{:target :search/find :transform identity})
      (reload-plugin! id)
      (is (= [:search/find] (list-entrypoints)))
      (detach! owner))))

(deftest reload-failures-preserve-bindings-and-definition
  (let [{:keys [register-entrypoint load-plugin reload-plugin! attach! detach! entrypoint-value
                inspect-entrypoint list-entrypoints]} (application)
        id "cordis/plugins/search"]
    (register-entrypoint :root 0)
    (write-plugin! "search.clj" '{:target :root :transform inc
                                  :install (fn [reg] (reg :limit 10) (reg :locked 7 {:unmodifiable true}))})
    (let [original (load-plugin id)
          owner (attach! original)
          child (attach! {:target :limit :transform #(if (= % 99) (throw (ex-info "Bad base" {})) (* % 2))})
          snapshot (fn [] (mapv (juxt inspect-entrypoint entrypoint-value) (list-entrypoints)))
          before (snapshot)]
      (doseq [[reason plugin]
              [["target changed" '{:target :other :transform inc}]
               ["removed an attached name" '{:target :root :transform dec}]
               ["installer threw" '{:target :root :transform dec
                                    :install (fn [r] (r :new 1) (throw (ex-info "Failed" {})))}]
               ["dependent transform threw" '{:target :root :transform dec :install (fn [r] (r :limit 99))}]
               ["dependent result rejected" '{:target :root :transform dec
                                              :install (fn [r] (r :limit 25 {:accepts? odd?}))}]
               ["duplicate registration" '{:target :root :transform dec :install (fn [r] (r :new 1) (r :new 2))}]
               ["protected declaration edited" '{:target :root :transform dec
                                                  :install (fn [r] (r :limit 25) (r :locked 8 {:unmodifiable true}))}]
               ["attached declaration locked" '{:target :root :transform dec
                                                 :install (fn [r] (r :limit 25 {:unmodifiable true}))}]]]
        (testing reason
          (write-plugin! "search.clj" plugin)
          (is (thrown? clojure.lang.ExceptionInfo (reload-plugin! id)))
          (is (identical? original (load-plugin id)))
          (is (= before (snapshot)))))
      (write-plugin! "search.clj" '(cordis-file-test/*event!* (ns-name *ns*))
                     '{:target :root :transform dec
                       :install (fn [r] (r :limit 25) (r :locked 7 {:unmodifiable true}))})
      (let [step core/step
            generation (atom nil)]
        (binding [*event!* #(reset! generation %)]
          (with-redefs [core/step (fn [program cut command]
                                    (when-not (and (= :finish (first command))
                                                   (contains? (get-in cut [:fibers (second command) :component :provides]) :limit))
                                      (step program cut command)))]
            (is (thrown? clojure.lang.ExceptionInfo (reload-plugin! id)))))
        (is (nil? (find-ns @generation))))
      (is (identical? original (load-plugin id)))
      (is (= before (snapshot)))
      (reload-plugin! id)
      (is (= [-1 50 7] (mapv entrypoint-value [:root :limit :locked])))
      (detach! child)
      (detach! owner))))

(deftest reload-reserves-each-owners-names
  (let [{:keys [register-entrypoint load-plugin reload-plugin! attach! inspect-entrypoint
                list-entrypoints entrypoint-value]} (application)
        id "cordis/plugins/owners"
        write-owners! (fn [plans]
                        (write-plugin! "owners.clj" (list 'def 'plans plans) '(def index (atom -1))
                          '{:target :root :transform identity
                            :install (fn [reg]
                                       (doseq [[name base] (nth plans (swap! index inc))]
                                         (reg name base)))}))]
    (register-entrypoint :root 0)
    (write-owners! [[[:left 1]] [[:right 2]]])
    (let [original (load-plugin id)
          owners [(attach! original) (attach! original)]]
      (doseq [plans [[[] [[:left 3]]] [[[:left 3] [:left 4]] []]]]
        (write-owners! plans)
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Duplicate entrypoint" (reload-plugin! id)))
        (is (identical? original (load-plugin id)))
        (is (= [1 2] (mapv entrypoint-value [:left :right])))
        (is (= owners (mapv #(:owner (inspect-entrypoint %)) [:left :right]))))
      (write-owners! [[] [[:right 5]]])
      (reload-plugin! id)
      (is (= [:right :root] (list-entrypoints)))
      (is (= 5 (entrypoint-value :right)))
      (is (identical? (second owners) (:owner (inspect-entrypoint :right)))))))

(deftest reload-publishes-all-handles-together
  (let [{:keys [register-entrypoint load-plugin reload-plugin! attach! inspect-entrypoint entrypoint-value]}
        (application)
        id "cordis/plugins/slots"
        write-slots! (fn [base]
                       (write-plugin! "slots.clj" (list 'def 'base base) '(def counter (atom 0))
                         '{:target :root :transform #(+ % base)
                           :install (fn [reg]
                                      (let [i (swap! counter inc)]
                                        (reg (keyword "slot" (str "n" i)) (+ base i))
                                        (cordis-file-test/*event!* i)))}))
        calls (atom [])
        entered (promise) release (promise)]
    (register-entrypoint :root 0)
    (write-slots! 10)
    (let [original (load-plugin id)
          handles [(attach! original) (attach! original)]
          names [:slot/n1 :slot/n2]]
      (write-slots! 25)
      (let [reload (binding [*event!* (fn [i]
                                        (swap! calls conj i)
                                        (when (= i 2)
                                          (deliver entered true)
                                          (when (= :timeout (deref release 5000 :timeout))
                                            (throw (ex-info "Reload timed out" {})))))]
                     (future (reload-plugin! id)))]
        (try
          (is (= true (deref entered 5000 :timeout)))
          (is (identical? original (load-plugin id)))
          (is (= [20 11 12] (mapv entrypoint-value (cons :root names))))
          (finally (deliver release true)))
        (is (identical? (deref reload 5000 :timeout) (load-plugin id)))
        (is (= [1 2] @calls))
        (is (= [50 26 27] (mapv entrypoint-value (cons :root names))))
        (is (= handles (:attachments (inspect-entrypoint :root))))
        (is (= handles (mapv #(:owner (inspect-entrypoint %)) names)))))))

(deftest declared-and-explicit-attachment-targets
  (let [{:keys [register-plugin! register-entrypoint load-plugin reload-plugin! attach!
                detach! entrypoint-value]} (application)
        id "cordis/plugins/scale"]
    (write-plugin! "scale.clj" '{:target :a :transform inc})
    (is (thrown? clojure.lang.ExceptionInfo (register-plugin! id)))
    (register-entrypoint :b 10 {:accepts? pos-int?})
    (let [plugin (load-plugin id)
          pinned (attach! plugin :b)]
      (doseq [invalid [(dissoc plugin :target) (assoc plugin :target "a")]]
        (is (thrown-with-msg? clojure.lang.ExceptionInfo #"target entrypoint keyword" (attach! invalid :b))))
      (is (thrown? clojure.lang.ExceptionInfo (attach! plugin nil)))
      (register-entrypoint :a 1)
      (let [default (register-plugin! id)]
        (write-plugin! "scale.clj" '{:target :a :transform #(* 2 %)})
        (reload-plugin! id)
        (is (= [2 20] (mapv entrypoint-value [:a :b])))
        (write-plugin! "scale.clj" '{:target :a :transform (constantly -1)})
        (is (thrown? clojure.lang.ExceptionInfo (reload-plugin! id)))
        (is (= [2 20] (mapv entrypoint-value [:a :b])))
        (detach! default))
      (write-plugin! "scale.clj" '{:target :new :transform dec})
      (reload-plugin! id)
      (is (= [1 9] (mapv entrypoint-value [:a :b])))
      (detach! pinned)
      (is (= 10 (entrypoint-value :b))))))

(deftest declarative-file-plugin-hot-reload-cascades-dependents
  (let [{:keys [register-plugin! reload-plugin! entrypoint-value list-fibers]} (application)
        hub-id "cordis/plugins/hub"
        db-id "cordis/plugins/db"
        feature-id "cordis/plugins/feature"]
    (write-plugin! "hub.clj" '{:provides {:app/ext (sorted-map)} :options {:app/ext {:accepts? map?}}})
    (write-plugin! "db.clj" '{:provides {:db/version 1} :options {:db/version {:accepts? pos-int?}}})
    (write-plugin! "feature.clj"
      '{:requires #{:app/ext :db/version}
        :extends {:app/ext {:assoc [:feature :live]}}})
    ;; Register consumer before provider: stays dormant until db arrives.
    (register-plugin! hub-id)
    (register-plugin! feature-id)
    (is (= {} (entrypoint-value :app/ext)))
    (register-plugin! db-id)
    (is (= {:feature :live} (entrypoint-value :app/ext)))
    (is (= 1 (entrypoint-value :db/version)))
    ;; Hot-reload db.clj: cordis.core unloads feature, replaces db, and reactivates feature.
    (write-plugin! "db.clj" '{:provides {:db/version 2} :options {:db/version {:accepts? pos-int?}}})
    (reload-plugin! db-id)
    (is (= 2 (entrypoint-value :db/version)))
    (is (= {:feature :live} (entrypoint-value :app/ext)))
    (is (= #{:active} (set (map :phase (list-fibers)))))))

(deftest reload-restores-all-handles-before-validating-surviving-transforms
  ;; Finding 2: two handles of one file (each inc) + surviving (-2) on nonnegative slot starting at 0.
  (let [{:keys [register-entrypoint load-plugin attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/stepper"]
    (register-entrypoint :n 0 {:accepts? (complement neg?)})
    (write-plugin! "stepper.clj" '{:target :n :transform inc})
    (let [plugin (load-plugin id)]
      (attach! plugin)
      (attach! plugin)
      (attach! {:target :n :transform #(- % 2)})
      (is (= 0 (entrypoint-value :n)))
      (reload-plugin! id)
      (is (= 0 (entrypoint-value :n))))))

(deftest inactive-provider-reload-still-enforces-protected-declarations
  ;; Finding 5: removing a dependency must not let reload edit an :unmodifiable provision.
  (let [{:keys [register-plugin! attach! detach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/locked-provider"]
    (write-plugin! "locked-provider.clj"
      '{:requires #{:dep}
        :provides {:locked 7}
        :options {:locked {:unmodifiable true}}})
    (let [dep-h (attach! {:provides {:dep :v1}})]
      (register-plugin! id)
      (is (= 7 (entrypoint-value :locked)))
      (detach! dep-h)
      (write-plugin! "locked-provider.clj"
        '{:requires #{:dep}
          :provides {:locked 8}
          :options {:locked {:unmodifiable true}}})
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"unmodifiable" (reload-plugin! id)))
      (attach! {:provides {:dep :v2}})
      (is (= 7 (entrypoint-value :locked))))))

(deftest pinned-override-cannot-be-lost-or-collide-on-reload
  ;; Finding 6: reloading a pinned handle without :target or with colliding :extends must fail.
  (let [{:keys [register-entrypoint load-plugin attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/pin"]
    (register-entrypoint :a 1)
    (register-entrypoint :b 10)
    (write-plugin! "pin.clj" '{:target :a :transform inc})
    (attach! (load-plugin id) :b)
    (is (= [1 11] (mapv entrypoint-value [:a :b])))
    (write-plugin! "pin.clj" '{:extends {:a {:transform inc}}})
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"pinned attachment" (reload-plugin! id)))
    (write-plugin! "pin.clj" '{:target :a :transform inc :extends {:b {:transform dec}}})
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Duplicate extension" (reload-plugin! id)))
    (is (= [1 11] (mapv entrypoint-value [:a :b])))))

(deftest reload-validates-target-before-installer-and-reports-renewal-errors-in-registrar
  ;; Finding 7: target transform rejection skips :install, and renewal errors are catchable inside :install.
  (let [{:keys [register-entrypoint register-plugin! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/guarded"
        events (atom [])]
    (register-entrypoint :root 1 {:accepts? pos-int?})
    (write-plugin! "guarded.clj"
      '{:target :root :transform inc
        :install (fn [reg] (reg :locked 7 {:unmodifiable true}))})
    (register-plugin! id)
    (is (= [2 7] (mapv entrypoint-value [:root :locked])))
    ;; Failing target transform must reject before invoking :install.
    (write-plugin! "guarded.clj"
      '{:target :root :transform (constantly -5)
        :install (fn [reg]
                   (cordis-file-test/*event!* :installer-ran)
                   (reg :locked 7 {:unmodifiable true}))})
    (binding [*event!* #(swap! events conj %)]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"predicate" (reload-plugin! id)))
      (is (empty? @events)))
    ;; Renewal rejection happens inside (reg ...), so the installer can catch it and retry.
    (write-plugin! "guarded.clj"
      '{:target :root :transform #(+ % 3)
        :install (fn [reg]
                   (try
                     (reg :locked 8 {:unmodifiable true})
                     (catch clojure.lang.ExceptionInfo _
                       (cordis-file-test/*event!* :recovered)
                       (reg :locked 7 {:unmodifiable true}))))})
    (binding [*event!* #(swap! events conj %)]
      (reload-plugin! id)
      (is (= [:recovered] @events)))
    (is (= [4 7] (mapv entrypoint-value [:root :locked])))))

(deftest reload-excludes-suspending-dependents-and-handles-child-provisions
  ;; Follow-up Finding 1: dropping :gate and inc suspends the dependent dec plugin cleanly.
  (let [{:keys [register-entrypoint register-plugin! attach! reload-plugin! entrypoint-value list-fibers]} (application)
        id "cordis/plugins/gated"]
    (register-entrypoint :n 0 {:accepts? (complement neg?)})
    (write-plugin! "gated.clj"
      '{:provides {:gate true}
        :extends {:n {:transform inc}}})
    (register-plugin! id)
    (attach! {:requires #{:gate} :extends {:n {:transform dec}}})
    (is (= 0 (entrypoint-value :n)))
    (write-plugin! "gated.clj" '{:provides {:other true}})
    (reload-plugin! id)
    (is (= 0 (entrypoint-value :n)))
    (is (true? (entrypoint-value :other)))
    (is (= 1 (count (filter #(= :inactive (:phase %)) (list-fibers))))))

  ;; Follow-up Finding 2a: reloading unchanged file with dormant interdependent children succeeds.
  (let [{:keys [register-entrypoint register-plugin! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/dormant-children"]
    (register-entrypoint :counter 0 {:accepts? (complement neg?)})
    (write-plugin! "dormant-children.clj"
      '{:children [{:requires #{:env} :provides {:ready true} :extends {:counter {:transform inc}}}
                   {:requires #{:ready} :extends {:counter {:transform dec}}}]})
    (register-plugin! id)
    (reload-plugin! id)
    (is (= 0 (entrypoint-value :counter)))
    (register-entrypoint :env true)
    (is (= 0 (entrypoint-value :counter))))

  ;; Follow-up Finding 2b: newly enabled sibling child's invalid transform rejects before :install runs.
  (let [{:keys [register-entrypoint register-plugin! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/enabling-child"
        events (atom [])]
    (register-entrypoint :counter 0 {:accepts? (complement neg?)})
    (write-plugin! "enabling-child.clj"
      '{:children [{:requires #{:ready} :extends {:counter {:transform (constantly -1)}}}]})
    (register-plugin! id)
    (write-plugin! "enabling-child.clj"
      '{:children [{:provides {:ready true}}
                   {:requires #{:ready} :extends {:counter {:transform (constantly -1)}}}]
        :install (fn [reg]
                   (cordis-file-test/*event!* :installer-ran)
                   (reg :side 1))})
    (binding [*event!* #(swap! events conj %)]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"predicate" (reload-plugin! id)))
      (is (empty? @events)))
    (is (= 0 (entrypoint-value :counter))))

  ;; Follow-up Finding 3: surviving transforms replay inside the renewal registrar so fallback retries succeed.
  (let [{:keys [register-entrypoint register-plugin! attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/sized"
        events (atom [])]
    (register-entrypoint :root 0)
    (write-plugin! "sized.clj"
      '{:target :root :transform identity
        :install (fn [reg] (reg :size 3 {:accepts? pos-int?}))})
    (register-plugin! id)
    (attach! {:target :size :transform dec})
    (is (= 2 (entrypoint-value :size)))
    (write-plugin! "sized.clj"
      '{:target :root :transform identity
        :install (fn [reg]
                   (try
                     (reg :size 1 {:accepts? pos-int?})
                     (catch clojure.lang.ExceptionInfo _
                       (cordis-file-test/*event!* :retried)
                       (reg :size 2 {:accepts? pos-int?}))))})
    (binding [*event!* #(swap! events conj %)]
      (reload-plugin! id)
      (is (= [:retried] @events)))
    (is (= 1 (entrypoint-value :size))))

  ;; Follow-up Finding 5: removing an owned slot together with its own child extension succeeds.
  (let [{:keys [register-plugin! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/self-ext"]
    (write-plugin! "self-ext.clj"
      '{:provides {:owned {}}
        :children [{:extends {:owned {:assoc [:k :v]}}}]})
    (register-plugin! id)
    (is (= {:k :v} (entrypoint-value :owned)))
    (write-plugin! "self-ext.clj" '{:provides {:other 42}})
    (reload-plugin! id)
    (is (= 42 (entrypoint-value :other)))
    (is (thrown? clojure.lang.ExceptionInfo (entrypoint-value :owned)))))

(deftest second-follow-up-review-reload-regressions
  ;; Finding 1a: unchanged file providing :n = 0 with child inc + external dec reloads cleanly.
  (let [{:keys [register-plugin! attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/child-inc"]
    (write-plugin! "child-inc.clj"
      '{:provides {:n 0}
        :options {:n {:accepts? (complement neg?)}}
        :children [{:extends {:n {:transform inc}}}]})
    (register-plugin! id)
    (attach! {:target :n :transform dec})
    (is (= 0 (entrypoint-value :n)))
    (reload-plugin! id)
    (is (= 0 (entrypoint-value :n))))

  ;; Finding 1b: dropping :gate suspends its dependent dec so renewing :n = 0 succeeds.
  (let [{:keys [register-plugin! attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/gated-n"]
    (write-plugin! "gated-n.clj"
      '{:provides {:n 1 :gate true}
        :options {:n {:accepts? (complement neg?)}}})
    (register-plugin! id)
    (attach! {:requires #{:gate} :extends {:n {:transform dec}}})
    (is (= 0 (entrypoint-value :n)))
    (write-plugin! "gated-n.clj"
      '{:provides {:n 0}
        :options {:n {:accepts? (complement neg?)}}})
    (reload-plugin! id)
    (is (= 0 (entrypoint-value :n))))

  ;; Finding 2: unchanged file registering :gate in :install with :gate-dependent inc + external dec reloads.
  (let [{:keys [register-entrypoint register-plugin! attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/install-gate"]
    (register-entrypoint :n 0 {:accepts? (complement neg?)})
    (write-plugin! "install-gate.clj"
      '{:target :n :transform identity
        :install (fn [reg] (reg :gate true))})
    (register-plugin! id)
    (attach! {:requires #{:gate} :extends {:n {:transform inc}}})
    (attach! {:target :n :transform dec})
    (is (= 0 (entrypoint-value :n)))
    (reload-plugin! id)
    (is (= 0 (entrypoint-value :n))))

  ;; Finding 3: child transform breaking declaratively owned :n rejects before :install runs.
  (let [{:keys [register-plugin! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/owned-child-probe"
        events (atom [])]
    (write-plugin! "owned-child-probe.clj"
      '{:provides {:n 1}
        :options {:n {:accepts? pos-int?}}
        :children [{:extends {:n {:transform identity}}}]})
    (register-plugin! id)
    (write-plugin! "owned-child-probe.clj"
      '{:provides {:n 1}
        :options {:n {:accepts? pos-int?}}
        :children [{:extends {:n {:transform dec}}}]
        :install (fn [reg]
                   (cordis-file-test/*event!* :installer-ran)
                   (reg :side 1))})
    (binding [*event!* #(swap! events conj %)]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"predicate" (reload-plugin! id)))
      (is (empty? @events)))
    (is (= 1 (entrypoint-value :n))))

  ;; Finding 4: unchanged :unmodifiable provision retains dormant consumer on reload,
  ;; while still rejecting modification if the dormant consumer later activates.
  (let [{:keys [register-entrypoint register-plugin! attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/protected-dormant"]
    (attach! {:requires #{:absent} :extends {:n {:transform inc}}})
    (write-plugin! "protected-dormant.clj"
      '{:provides {:n 2}
        :options {:n {:unmodifiable true}}})
    (register-plugin! id)
    (is (= 2 (entrypoint-value :n)))
    (reload-plugin! id)
    (is (= 2 (entrypoint-value :n)))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"unmodifiable"
                          (register-entrypoint :absent true)))
    (is (= 2 (entrypoint-value :n))))

  ;; Finding 5 (reload): installer trying to register parent-required :gate can catch and fall back.
  (let [{:keys [register-entrypoint register-plugin! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/self-dep-reload"
        events (atom [])]
    (register-entrypoint :gate true)
    (write-plugin! "self-dep-reload.clj"
      '{:requires #{:gate}
        :install (fn [reg] (reg :index 1))})
    (register-plugin! id)
    (is (= 1 (entrypoint-value :index)))
    (write-plugin! "self-dep-reload.clj"
      '{:requires #{:gate}
        :install (fn [reg]
                   (try
                     (reg :gate 99)
                     (catch clojure.lang.ExceptionInfo _
                       (cordis-file-test/*event!* :fallback)
                       (reg :index 2))))})
    (binding [*event!* #(swap! events conj %)]
      (reload-plugin! id)
      (is (= [:fallback] @events)))
    (is (= 2 (entrypoint-value :index)))))

(deftest third-follow-up-review-reload-regressions
  ;; Finding 1a: earlier registrar call :gate is visible when renewing :size 0 (no bogus fallback).
  (let [{:keys [register-plugin! attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/gated-size"]
    (write-plugin! "gated-size.clj"
      '{:children [{:requires #{:gate} :extends {:size {:transform inc}}}]
        :install (fn [reg]
                   (reg :gate true)
                   (try
                     (reg :size 0 {:accepts? (complement neg?)})
                     (catch clojure.lang.ExceptionInfo _
                       (reg :size 2 {:accepts? (complement neg?)}))))})
    (register-plugin! id)
    (attach! {:target :size :transform dec})
    (is (= 0 (entrypoint-value :size)))
    (reload-plugin! id)
    (is (= 0 (entrypoint-value :size))))

  ;; Finding 1b: renewing :gate first un-defers :size so external :gate-dependent dec triggers fallback.
  (let [{:keys [register-plugin! attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/gated-retry"
        events (atom [])]
    (write-plugin! "gated-retry.clj"
      '{:install (fn [reg]
                   (reg :gate true)
                   (reg :size 3 {:accepts? pos-int?}))})
    (register-plugin! id)
    (attach! {:requires #{:gate} :extends {:size {:transform dec}}})
    (is (= 2 (entrypoint-value :size)))
    (write-plugin! "gated-retry.clj"
      '{:install (fn [reg]
                   (reg :gate true)
                   (try
                     (reg :size 1 {:accepts? pos-int?})
                     (catch clojure.lang.ExceptionInfo _
                       (cordis-file-test/*event!* :retried)
                       (reg :size 2 {:accepts? pos-int?}))))})
    (binding [*event!* #(swap! events conj %)]
      (reload-plugin! id)
      (is (= [:retried] @events)))
    (is (= 1 (entrypoint-value :size))))

  ;; Finding 2: replacement's own child relying on installer's :gate defers counter check on unchanged reload.
  (let [{:keys [register-entrypoint register-plugin! attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/self-child-gate"]
    (register-entrypoint :n 0 {:accepts? (complement neg?)})
    (write-plugin! "self-child-gate.clj"
      '{:children [{:requires #{:gate} :extends {:n {:transform inc}}}]
        :install (fn [reg] (reg :gate true))})
    (register-plugin! id)
    (attach! {:target :n :transform dec})
    (is (= 0 (entrypoint-value :n)))
    (reload-plugin! id)
    (is (= 0 (entrypoint-value :n))))

  ;; Finding 3a & 3b: moving :gate from :provides into :install, and introducing a new :install key.
  (let [{:keys [register-entrypoint register-plugin! attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/move-gate"]
    (register-entrypoint :n 0 {:accepts? (complement neg?)})
    (write-plugin! "move-gate.clj"
      '{:target :n :transform identity
        :provides {:gate true}})
    (register-plugin! id)
    (attach! {:requires #{:gate} :extends {:n {:transform inc}}})
    (attach! {:target :n :transform dec})
    (is (= 0 (entrypoint-value :n)))
    (write-plugin! "move-gate.clj"
      '{:target :n :transform identity
        :install (fn [reg] (reg :gate true))})
    (reload-plugin! id)
    (is (= 0 (entrypoint-value :n))))

  ;; Finding 3b: introducing a brand-new :install key wakes a waiting dormant plugin that rescues :n.
  (let [{:keys [register-entrypoint register-plugin! attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/new-gate"]
    (register-entrypoint :n 0 {:accepts? (complement neg?)})
    (attach! {:requires #{:gate} :extends {:n {:transform inc}}})
    (write-plugin! "new-gate.clj" '{:target :n :transform identity})
    (register-plugin! id)
    (write-plugin! "new-gate.clj"
      '{:target :n :transform dec
        :install (fn [reg] (reg :gate true))})
    (reload-plugin! id)
    (is (= 0 (entrypoint-value :n))))

  ;; Finding 4: child's :gate requirement does not defer parent's failing transform on :counter.
  (let [{:keys [register-entrypoint register-plugin! attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/sep-child"
        events (atom [])]
    (register-entrypoint :counter 1 {:accepts? pos-int?})
    (write-plugin! "sep-child.clj"
      '{:target :counter :transform identity
        :install (fn [reg] (reg :gate true))})
    (register-plugin! id)
    (attach! {:extends {:counter {:transform identity}}
              :children [{:requires #{:gate} :provides {:flag true}}]})
    (write-plugin! "sep-child.clj"
      '{:target :counter :transform dec
        :install (fn [reg]
                   (cordis-file-test/*event!* :installer-ran)
                   (reg :gate true))})
    (binding [*event!* #(swap! events conj %)]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"predicate" (reload-plugin! id)))
      (is (empty? @events)))
    (is (= 1 (entrypoint-value :counter))))

  ;; Finding 5: probe checks external slot :n broken when declarative :ready wakes a dormant plugin.
  (let [{:keys [register-entrypoint register-plugin! attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/wake-ext"
        events (atom [])]
    (register-entrypoint :n 1 {:accepts? pos-int?})
    (attach! {:requires #{:ready} :extends {:n {:transform dec}}})
    (write-plugin! "wake-ext.clj" '{:provides {:a true}})
    (register-plugin! id)
    (write-plugin! "wake-ext.clj"
      '{:provides {:ready true}
        :install (fn [reg]
                   (cordis-file-test/*event!* :installer-ran)
                   (reg :b true))})
    (binding [*event!* #(swap! events conj %)]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"predicate" (reload-plugin! id)))
      (is (empty? @events)))
    (is (= 1 (entrypoint-value :n))))

  ;; Finding 6: reloading 64 handles of one file runs 64 transform calls (linear, not O(n^2)).
  (let [{:keys [register-entrypoint load-plugin attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/inc64"
        calls (atom 0)]
    (register-entrypoint :n 0)
    (write-plugin! "inc64.clj"
      '{:target :n :transform (fn [x] (cordis-file-test/*event!* :call) (inc x))})
    (binding [*event!* (fn [_] (swap! calls inc))]
      (let [p (load-plugin id)]
        (dotimes [_ 64] (attach! p)))
      (is (= 64 (entrypoint-value :n)))
      (is (= 64 @calls))
      (reset! calls 0)
      (reload-plugin! id)
      (is (= 64 (entrypoint-value :n)))
      (is (= 64 @calls))))

  ;; Finding 10: reloading a declarative file into a legacy descriptor with missing target throws Unknown entrypoint.
  (let [{:keys [register-plugin! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/switch-legacy"]
    (write-plugin! "switch-legacy.clj" '{:provides {:old 1}})
    (register-plugin! id)
    (write-plugin! "switch-legacy.clj" '{:target :missing :transform identity})
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Unknown entrypoint" (reload-plugin! id)))
    (is (= 1 (entrypoint-value :old))))

  ;; Finding 12 (reload): first-time registration of :size inside reload installer reports dormant dec rejection.
  (let [{:keys [register-plugin! attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/first-size"
        events (atom [])]
    (attach! {:extends {:size {:transform dec}}})
    (write-plugin! "first-size.clj" '{:provides {:placeholder true}})
    (register-plugin! id)
    (write-plugin! "first-size.clj"
      '{:install (fn [reg]
                   (try
                     (reg :size 1 {:accepts? pos-int?})
                     (catch clojure.lang.ExceptionInfo _
                       (cordis-file-test/*event!* :retried)
                       (reg :size 2 {:accepts? pos-int?}))))})
    (binding [*event!* #(swap! events conj %)]
      (reload-plugin! id)
      (is (= [:retried] @events)))
    (is (= 1 (entrypoint-value :size))))

  ;; Finding 13 (reload): editing working providers into a closed child cycle fails and retains previous bindings.
  (let [{:keys [register-plugin! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/cycle-edit"]
    (write-plugin! "cycle-edit.clj"
      '{:children [{:provides {:left 1}} {:provides {:right 2}}]})
    (register-plugin! id)
    (is (= [1 2] (mapv entrypoint-value [:left :right])))
    (write-plugin! "cycle-edit.clj"
      '{:children [{:requires #{:right} :provides {:left 1}}
                   {:requires #{:left} :provides {:right 2}}]})
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Cyclic dependency" (reload-plugin! id)))
    (is (= [1 2] (mapv entrypoint-value [:left :right])))))

(deftest fourth-follow-up-review-reload-regressions
  ;; Finding 1 (Repro A): external :install-owned :mid propagates taint in deferred-probe-slots on unchanged reload.
  (let [{:keys [register-entrypoint register-plugin! attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/ext-install-chain"]
    (register-entrypoint :app/run 0)
    (register-entrypoint :n 0 {:accepts? (complement neg?)})
    (write-plugin! "ext-install-chain.clj"
      '{:target :app/run :transform identity
        :install (fn [reg] (reg :gate true))})
    (register-plugin! id)
    (attach! {:requires #{:gate} :install (fn [reg] (reg :mid true))})
    (attach! {:requires #{:mid} :extends {:n {:transform inc}}})
    (attach! {:target :n :transform dec})
    (is (= 0 (entrypoint-value :n)))
    (reload-plugin! id)
    (is (= 0 (entrypoint-value :n))))

  ;; Finding 1 (Repro B): external :install-owned :mid defers :size inside installer so no bogus fallback fires.
  (let [{:keys [register-entrypoint register-plugin! attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/ext-install-size"]
    (register-entrypoint :app/run 0)
    (write-plugin! "ext-install-size.clj"
      '{:target :app/run :transform identity
        :install (fn [reg]
                   (try
                     (reg :size 0 {:accepts? (complement neg?)})
                     (catch clojure.lang.ExceptionInfo _
                       (reg :size 2 {:accepts? (complement neg?)})))
                   (reg :gate true))})
    (register-plugin! id)
    (attach! {:requires #{:gate} :install (fn [reg] (reg :mid true))})
    (attach! {:requires #{:mid} :extends {:size {:transform inc}}})
    (attach! {:target :size :transform dec})
    (is (= 0 (entrypoint-value :size)))
    (reload-plugin! id)
    (is (= 0 (entrypoint-value :size))))

  ;; Finding 2: unchanged reload of a live legacy plugin while its declarative target is suspended succeeds,
  ;; while switching a declarative plugin onto an inactive legacy target fails with :inactive.
  (let [{:keys [register-plugin! attach! detach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/legacy-suspended"
        switch-id "cordis/plugins/switch-inactive"]
    (let [dep-h (attach! {:provides {:dep true}})]
      (attach! {:requires #{:dep} :provides {:b 1}})
      (write-plugin! "legacy-suspended.clj" '{:target :b :transform inc})
      (register-plugin! id)
      (is (= 2 (entrypoint-value :b)))
      (detach! dep-h)
      (reload-plugin! id)
      (attach! {:provides {:dep true}})
      (is (= 2 (entrypoint-value :b))))
    (attach! {:requires #{:absent} :provides {:dormant 1}})
    (write-plugin! "switch-inactive.clj" '{:provides {:old 1}})
    (register-plugin! switch-id)
    (write-plugin! "switch-inactive.clj" '{:target :dormant :transform inc})
    (let [ex (try (reload-plugin! switch-id) nil (catch clojure.lang.ExceptionInfo e e))]
      (is (some? ex))
      (is (= :inactive (:reason (ex-data ex)))))
    (write-plugin! "switch-inactive.clj" '{:target :old :transform identity})
    (let [ex (try (reload-plugin! switch-id) nil (catch clojure.lang.ExceptionInfo e e))]
      (is (some? ex))
      (is (nil? (:reason (ex-data ex))))
      (is (re-find #"Unknown entrypoint" (ex-message ex))))
    (is (= 1 (entrypoint-value :old))))

  ;; Finding 3 (reload, Repro A & B): in-registrar validation checks all non-deferred active slots.
  (let [{:keys [register-entrypoint register-plugin! attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/reg-other-slot"
        events (atom [])]
    (register-entrypoint :n 1 {:accepts? pos?})
    (attach! {:requires #{:gate} :extends {:n {:transform dec}}})
    (write-plugin! "reg-other-slot.clj" '{:provides {:placeholder true}})
    (register-plugin! id)
    (write-plugin! "reg-other-slot.clj"
      '{:install (fn [reg]
                   (try
                     (reg :gate true)
                     (catch clojure.lang.ExceptionInfo _
                       (cordis-file-test/*event!* :fallback)
                       (reg :safe true))))})
    (binding [*event!* #(swap! events conj %)]
      (reload-plugin! id)
      (is (= [:fallback] @events)))
    (is (= 1 (entrypoint-value :n)))
    (is (= true (entrypoint-value :safe))))

  ;; Finding 4: multi-handle reload intersects remaining handles' parent requirements for forbidden-keys.
  (let [{:keys [register-entrypoint load-plugin attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/multi-pin"]
    (register-entrypoint :n 1 {:accepts? pos?})
    (attach! {:requires #{:b} :extends {:n {:transform inc}}})
    (write-plugin! "multi-pin.clj" '{:requires #{} :target :n :transform identity})
    (let [p (load-plugin id)]
      (attach! p)
      (attach! p :b))
    (write-plugin! "multi-pin.clj"
      '{:requires #{} :target :n :transform dec
        :install (fn [reg]
                   (try
                     (reg :b 10)
                     (catch clojure.lang.ExceptionInfo _ nil)))})
    (reload-plugin! id)
    (is (= 1 (entrypoint-value :n)))
    (is (= 9 (entrypoint-value :b)))))

(defn- assert-kernel-invariants! [app]
  (let [{:keys [list-entrypoints inspect-entrypoint inspect-kernel list-fibers]} app
        cut (inspect-kernel)
        fibers (:fibers cut)
        active-bindings (into #{} (for [[_ {:keys [phase table]}] fibers
                                        :when (= :active phase)
                                        k (keys table)]
                                    k))]
    (is (= (vec (sort active-bindings)) (list-entrypoints)))
    (doseq [[actor {:keys [phase retired? component view table]}] fibers]
      (is (not retired?) (str "Retired fiber left resident: " actor))
      (is (contains? #{:active :inactive} phase) (str "Transient phase left resident: " actor " " phase))
      (if (= :active phase)
        (doseq [req (:requires component)]
          (let [prov-actor (get view req)
                prov (get fibers prov-actor)]
            (is (some? prov) (str actor " missing routed provider for " req))
            (is (= :active (:phase prov)) (str actor " routed to inactive provider " prov-actor))
            (is (contains? (:table prov) req) (str prov-actor " does not bind " req))))
        (is (not (every? active-bindings (:requires component)))
            (str "Inactive fiber had all requirements satisfied: " actor))))
    (doseq [k active-bindings]
      (let [{:keys [attachments]} (inspect-entrypoint k)]
        (is (= (count attachments) (count (set attachments)))
            (str "Duplicate attachment handles on " k))))
    (is (every? #(contains? #{:active :inactive} (:phase %)) (list-fibers)))))

(defn- logical-snapshot [app handle->tag]
  (let [{:keys [list-entrypoints entrypoint-value inspect-entrypoint inspect-kernel list-fibers]} app
        eps (list-entrypoints)
        actor->owner (into {}
                           (map (fn [{:keys [actor handle parent]}]
                                  [actor (get handle->tag handle (when parent :child))]))
                           (list-fibers))
        cut (inspect-kernel)]
    {:entrypoints eps
     :values (into {} (map (fn [k] [k (entrypoint-value k)])) eps)
     :owners (into {} (map (fn [k] [k (get handle->tag (:owner (inspect-entrypoint k)))])) eps)
     :attachments (into {} (map (fn [k] [k (mapv handle->tag (:attachments (inspect-entrypoint k)))])) eps)
     :active-routes (into #{}
                          (for [[_ {:keys [phase component view]}] (:fibers cut)
                                :when (= :active phase)
                                req (:requires component)]
                            [req (contains? (:table (get (:fibers cut) (get view req))) req)]))}))

(deftest final-polish-same-reload-pin-boundary-abort-and-property-invariants
  ;; Codex #1: unchanged reload succeeds when one handle of the same file supplies another pinned handle's target.
  (let [{:keys [register-entrypoint load-plugin attach! reload-plugin! entrypoint-value inspect-entrypoint]} (application)
        id "cordis/plugins/same-file-pin"]
    (register-entrypoint :root 0)
    (write-plugin! "same-file-pin.clj"
      '{:target :root :transform inc
        :install (fn [reg]
                   (try (reg :child 10)
                        (catch clojure.lang.ExceptionInfo _ nil)))})
    (let [p (load-plugin id)
          h1 (attach! p)
          h2 (attach! p :child)]
      (is (= 1 (entrypoint-value :root)))
      (is (= 11 (entrypoint-value :child)))
      (is (= h1 (:owner (inspect-entrypoint :child))))
      (is (= [h2] (:attachments (inspect-entrypoint :child))))
      (reload-plugin! id)
      (is (= 1 (entrypoint-value :root)))
      (is (= 11 (entrypoint-value :child)))
      (is (= h1 (:owner (inspect-entrypoint :child))))
      (is (= [h2] (:attachments (inspect-entrypoint :child))))))

  ;; Codex #5: multi-handle reload aborts before running the 2nd installer once the 1st omits :gate and settles failure.
  (let [{:keys [register-entrypoint load-plugin attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/boundary-abort"
        calls (atom 0)]
    (register-entrypoint :r1 0)
    (register-entrypoint :r2 0)
    (register-entrypoint :n 0 {:accepts? (complement neg?)})
    (write-plugin! "boundary-abort.clj"
      '{:target :r1 :transform inc
        :install (fn [reg]
                   (try (reg :gate true)
                        (catch clojure.lang.ExceptionInfo _ nil)))})
    (let [p (load-plugin id)]
      (attach! p)
      (attach! p :r2))
    (attach! {:requires #{:gate} :extends {:n {:transform inc}}})
    (attach! {:target :n :transform dec})
    (is (= 0 (entrypoint-value :n)))
    (write-plugin! "boundary-abort.clj"
      '{:target :r1 :transform inc
        :install (fn [_reg]
                   (cordis-file-test/*event!* :installer-call))})
    (binding [*event!* (fn [_] (swap! calls inc))]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"predicate" (reload-plugin! id)))
      (is (= 1 @calls)))
    (is (= 0 (entrypoint-value :n))))

  ;; Codex sign-off #1: switching two handles to mutually-targeting legacy transforms rejects
  ;; instead of silently withdrawing both active entrypoints.
  (let [{:keys [load-plugin attach! reload-plugin! list-entrypoints entrypoint-value]} (application)
        id "cordis/plugins/mutual-legacy"
        counter (atom 0)]
    (write-plugin! "mutual-legacy.clj"
      '{:target :left
        :children [{:extends {:left {:transform identity}}}]
        :install (fn [reg]
                   (let [n (cordis-file-test/*event!* :next)]
                     (reg (if (= 1 n) :left :right) n)))})
    (binding [*event!* (fn [_] (swap! counter inc))]
      (let [p (load-plugin id)]
        (attach! p :right)
        (attach! p :left))
      (is (= [:left :right] (list-entrypoints)))
      (reset! counter 0)
      (write-plugin! "mutual-legacy.clj"
        '{:target :left :transform identity
          :install (fn [reg]
                     (let [n (cordis-file-test/*event!* :next)]
                       (reg (if (= 1 n) :left :right) n)))})
      (let [ex (try (reload-plugin! id) nil (catch clojure.lang.ExceptionInfo e e))]
        (is (some? ex))
        (is (= :inactive (:reason (ex-data ex)))))
      (is (= [:left :right] (list-entrypoints)))
      (is (= [1 2] (mapv entrypoint-value [:left :right])))))

  ;; Codex sign-off #2: an unreachable renewal (owner blocked on a closed cycle) does not
  ;; suppress in-registrar recovery on another handle.
  (let [{:keys [register-entrypoint load-plugin attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/unreachable-renewal"
        calls (atom 0)
        retried (atom false)]
    (register-entrypoint :r1 0)
    (attach! {:requires #{:cyc-b} :provides {:cyc-a true}})
    (attach! {:requires #{:cyc-a} :provides {:cyc-b true}})
    (attach! {:requires #{:gate} :extends {:size {:transform inc}}})
    (attach! {:extends {:size {:transform dec}}})
    (write-plugin! "unreachable-renewal.clj"
      '{:requires #{} :target :r1 :transform identity
        :install (fn [reg]
                   (if (= 1 (cordis-file-test/*event!* :idx))
                     (reg :size 2 {:accepts? pos-int?})
                     (reg :gate true)))})
    (binding [*event!* (fn [_] (swap! calls inc))]
      (let [p (load-plugin id)]
        (attach! p)
        (attach! p :cyc-a))
      (is (= 1 (entrypoint-value :size)))
      (reset! calls 0)
      (write-plugin! "unreachable-renewal.clj"
        '{:requires #{} :target :r1 :transform identity
          :install (fn [reg]
                     (if (= 1 (cordis-file-test/*event!* :idx))
                       (try
                         (reg :size 1 {:accepts? pos-int?})
                         (catch clojure.lang.ExceptionInfo _
                           (cordis-file-test/*event!* :retried)
                           (reg :size 2 {:accepts? pos-int?})))
                       (reg :gate true)))})
      (binding [*event!* (fn [ev] (if (= ev :retried) (reset! retried true) (swap! calls inc)))]
        (reload-plugin! id))
      (is (true? @retried))
      (is (= 1 (entrypoint-value :size)))))

  ;; Codex sign-off #4: when handle 1 omits :child (which handle 2 is pinned to), reload fails
  ;; immediately before invoking handle 2's installer.
  (let [{:keys [register-entrypoint load-plugin attach! reload-plugin! entrypoint-value]} (application)
        id "cordis/plugins/omit-pinned-abort"
        calls (atom 0)]
    (register-entrypoint :root 0)
    (write-plugin! "omit-pinned-abort.clj"
      '{:target :root :transform inc
        :install (fn [reg]
                   (try (reg :child 10)
                        (catch clojure.lang.ExceptionInfo _ nil)))})
    (let [p (load-plugin id)]
      (attach! p)
      (attach! p :child))
    (is (= 11 (entrypoint-value :child)))
    (write-plugin! "omit-pinned-abort.clj"
      '{:target :root :transform inc
        :install (fn [_reg] (cordis-file-test/*event!* :call))})
    (binding [*event!* (fn [_] (swap! calls inc))]
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Reload would remove an entrypoint with attachments"
                            (reload-plugin! id)))
      (is (= 1 @calls)))
    (is (= 11 (entrypoint-value :child))))

  ;; Compact deterministic property/invariant test (24 seeds, in-memory):
  ;; guards kernel/quiescence invariants, rejected-edit rollback, unchanged-reload idempotence,
  ;; and reload-vs-fresh equivalence across :provides / :install / :children migrations.
  (let [base-spec (fn [seed k form]
                    (case form
                      :provides {:provides {k seed}}
                      :install {:install (fn [reg] (reg k seed))}
                      :children {:children [{:provides {k seed}}]}))]
    (dotimes [seed 24]
      (let [rng (java.util.Random. (long (+ 1000 seed)))
            forms [:provides :install :children]
            pick #(nth % (.nextInt rng (count %)))
            f0 (pick forms)
            f1 (pick forms)
            k-a :prop/a
            k-b :prop/b
            k-n :prop/n
            app (application)
            {:keys [register-entrypoint load-plugin attach! detach! reload-plugin! entrypoint-value]} app
            id-a (str "cordis/plugins/prop-a-" seed)
            id-b (str "cordis/plugins/prop-b-" seed)
            write-spec! (fn [fname form-expr] (write-plugin! fname form-expr))
            make-src (fn [k val form]
                       (case form
                         :provides {:provides {k val}}
                         :install {:install (list 'fn ['reg] (list 'reg k val))}
                         :children {:children [{:provides {k val}}]}))]
        (register-entrypoint k-n 0 {:accepts? (complement neg?)})
        (write-spec! (str "prop-a-" seed ".clj") (make-src k-a (inc seed) f0))
        (write-spec! (str "prop-b-" seed ".clj")
                     (if (even? seed)
                       {:requires #{k-a} :provides {k-b 10} :extends {k-n {:transform 'inc}}}
                       {:requires #{k-a} :extends {k-n {:transform 'inc}}
                        :children [{:provides {k-b 10}}]}))
        (let [h-a (attach! (load-plugin id-a))
              h-b (attach! (load-plugin id-b))
              h-dec (attach! {:requires #{k-b} :extends {k-n {:transform dec}}})
              h-tags {h-a :a h-b :b h-dec :dec}]
          (assert-kernel-invariants! app)
          ;; Unchanged reload idempotence
          (let [before (logical-snapshot app h-tags)]
            (reload-plugin! id-a)
            (reload-plugin! id-b)
            (assert-kernel-invariants! app)
            (is (= before (logical-snapshot app h-tags))))
          ;; Rejected edit preserves published snapshot
          (let [before (logical-snapshot app h-tags)]
            (write-spec! (str "prop-b-" seed ".clj")
                         {:requires #{k-a} :provides {k-b 10} :extends {k-n {:transform 'dec}}})
            (is (thrown? clojure.lang.ExceptionInfo (reload-plugin! id-b)))
            (assert-kernel-invariants! app)
            (is (= before (logical-snapshot app h-tags))))
          ;; Migrate k-a across :provides / :install / :children and compare against fresh build
          (let [next-val (+ 100 seed)]
            (write-spec! (str "prop-a-" seed ".clj") (make-src k-a next-val f1))
            (reload-plugin! id-a)
            (assert-kernel-invariants! app)
            ;; Build fresh app with the final descriptors in the same attachment order
            (let [fresh (application)
                  _ ((:register-entrypoint fresh) k-n 0 {:accepts? (complement neg?)})
                  fh-a ((:attach! fresh) (base-spec next-val k-a f1))
                  fh-b ((:attach! fresh)
                        (if (even? seed)
                          {:requires #{k-a} :provides {k-b 10} :extends {k-n {:transform inc}}}
                          {:requires #{k-a} :extends {k-n {:transform inc}}
                           :children [{:provides {k-b 10}}]}))
                  fh-dec ((:attach! fresh) {:requires #{k-b} :extends {k-n {:transform dec}}})
                  fh-tags {fh-a :a fh-b :b fh-dec :dec}]
              (assert-kernel-invariants! fresh)
              (is (= (logical-snapshot fresh fh-tags) (logical-snapshot app h-tags)))))
          ;; Detach cleanly and check invariants
          (detach! h-dec)
          (detach! h-b)
          (detach! h-a)
          (assert-kernel-invariants! app)
          (is (= 0 (entrypoint-value k-n))))))))

(deftest current-lookup-and-list-plugins
  (is (thrown-with-msg? clojure.lang.ExceptionInfo #"only be called while evaluating a file plugin"
                        (cordis/current-lookup)))
  (let [provider-file (io/file *plugin-dir* "fmt.clj")
        consumer-file (io/file *plugin-dir* "greet.clj")
        app1 (application)
        app2 (application)]
    (spit provider-file "{:provides {:fmt/wrap (fn [s] (str \"[\" s \"]\"))}}")
    (spit consumer-file
          "(require '[cordis :as cordis])
           (def ^:private lookup (cordis/current-lookup))
           {:requires #{:fmt/wrap}
            :provides {:greet/say (fn [name] ((lookup :fmt/wrap) name))}}")
    ;; Consumer loads before provider in app1; stays inactive until provider arrives.
    ((:register-plugin! app1) "cordis/plugins/greet")
    (is (= [{:id "cordis/plugins/greet"
             :file (str (.toRealPath (.toPath consumer-file) (make-array java.nio.file.LinkOption 0)))
             :attached? true
             :active? false
             :phases [:inactive]}]
           ((:list-plugins app1))))
    ((:register-plugin! app1) "cordis/plugins/fmt")
    (is (= "[Ada]" (((:entrypoint-value app1) :greet/say) "Ada")))
    (is (every? :active? ((:list-plugins app1))))
    ;; app2 gets its own isolated lookup binding.
    ((:register-plugin! app2) "cordis/plugins/fmt")
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"receiving application"
                          ((:attach! app2) ((:load-plugin app1) "cordis/plugins/greet"))))
    ((:register-plugin! app2) "cordis/plugins/greet")
    ((:attach! app2) {:target :fmt/wrap :transform (fn [f] (fn [s] (str "<<" (f s) ">>")))})
    (is (= "[Ada]" (((:entrypoint-value app1) :greet/say) "Ada")))
    (is (= "<<[Ada]>>" (((:entrypoint-value app2) :greet/say) "Ada")))
    ;; Hot-reloading provider immediately takes effect through consumer's lookup.
    (spit provider-file "{:provides {:fmt/wrap (fn [s] (str \"{\" s \"}\"))}}")
    ((:reload-plugin! app1) "cordis/plugins/fmt")
    (is (= "{Ada}" (((:entrypoint-value app1) :greet/say) "Ada")))
    (is (= "<<[Ada]>>" (((:entrypoint-value app2) :greet/say) "Ada")))))

(deftest file-evaluation-scope-expires-before-install
  (let [app (application)
        results (atom [])]
    (write-plugin! "scope.clj"
      '(def later (bound-fn [] (cordis/current-lookup)))
      '{:install (fn [_] (cordis-file-test/*event!* later))})
    (binding [*event!* (fn [later]
                         (swap! results conj later)
                         (is (thrown? clojure.lang.ExceptionInfo (cordis/current-lookup))))]
      ((:register-plugin! app) "cordis/plugins/scope"))
    (is (thrown? clojure.lang.ExceptionInfo ((first @results))))))

(deftest in-memory-plugin-define-reload-rollback-detach-and-budget
  (let [app (cordis/application {:plugin-path [*plugin-dir*] :generation-budget 3})
        {:keys [define-plugin! reload-plugin-source! detach-plugin! entrypoint-value plugin-source]} app]
    (let [r1 (define-plugin! "cordis/plugins/authored/calc"
                             "{:provides {:calc/op (fn [x] (+ x 1))}}")]
      (is (= 1 (:revision r1)))
      (is (= :memory (:origin r1)))
      (is (= 11 ((entrypoint-value :calc/op) 10)))
      (is (clojure.string/includes? (plugin-source "cordis/plugins/authored/calc") "+ x 1"))
      ;; Optimistic revision conflict rejected without consuming budget or mutating live value
      (let [err (try (reload-plugin-source! "cordis/plugins/authored/calc"
                                            "{:provides {:calc/op (fn [x] (+ x 99))}}"
                                            {:expected-revision 99})
                     (catch clojure.lang.ExceptionInfo e (ex-data e)))]
        (is (= :revision-conflict (:reason err)))
        (is (= 1 (:revision err))))
      ;; Live reload updates entrypoint and increments revision
      (let [r2 (reload-plugin-source! "cordis/plugins/authored/calc"
                                      "{:provides {:calc/op (fn [x] (* x 3))}}"
                                      {:expected-revision 1})]
        (is (= 2 (:revision r2)))
        (is (= 30 ((entrypoint-value :calc/op) 10))))
      ;; Broken reload rolls back atomically keeping previous generation active
      (is (thrown? clojure.lang.ExceptionInfo
                   (reload-plugin-source! "cordis/plugins/authored/calc"
                                          "(throw (ex-info \"boom\" {}))"
                                          {:expected-revision 2})))
      (is (= 30 ((entrypoint-value :calc/op) 10)))
      ;; Third accepted generation hits generation budget of 3; fourth is rejected
      (is (= 3 (:revision (reload-plugin-source! "cordis/plugins/authored/calc"
                                                 "{:provides {:calc/op (fn [x] (* x 5))}}"
                                                 {:expected-revision 2}))))
      (is (= 50 ((entrypoint-value :calc/op) 10)))
      (let [err (try (reload-plugin-source! "cordis/plugins/authored/calc"
                                            "{:provides {:calc/op (fn [x] (* x 7))}}"
                                            {:expected-revision 3})
                     (catch clojure.lang.ExceptionInfo e (ex-data e)))]
        (is (= :budget-exceeded (:reason err))))
      ;; Detach removes the plugin cleanly
      (is (= {:id "cordis/plugins/authored/calc" :detached? true}
             (detach-plugin! "cordis/plugins/authored/calc")))
      (is (thrown? clojure.lang.ExceptionInfo (entrypoint-value :calc/op))))))

(deftest detached-handles-do-not-block-redefinition
  (let [{:keys [define-plugin! detach! detach-plugin!]} (application)
        id "cordis/plugins/authored/reused"
        source "{:provides {:reused/example 1}}"
        first (define-plugin! id source)]
    (detach! (:handle first))
    (is (= 2 (:revision (define-plugin! id source))))
    (is (:detached? (detach-plugin! id)))))

(deftest round1-detach-plugin-same-id-handles-and-cascade
  ;; P1-2: detach-plugin! with same-ID parent+child handles succeeds both with and without
  ;; :cascade?, never crashes with "Unknown attachment", and keeps entries consistent across cascades.
  (let [id "cordis/plugins/self-child"
        ext-id "cordis/plugins/ext-child"]
    (write-plugin! "self-child.clj"
      '{:target :root :transform inc
        :install (fn [reg] (try (reg :child 10) (catch clojure.lang.ExceptionInfo _ nil)))})
    (write-plugin! "ext-child.clj"
      '{:target :child :transform #(* % 2)})
    ;; Without cascade: same-ID handles detach together deterministically even with >8 handles in state
    (let [{:keys [register-entrypoint load-plugin attach! detach-plugin! entrypoint-value list-plugins]} (application)]
      (register-entrypoint :root 0)
      (dotimes [i 10]
        (let [k (keyword (str "pad-" i))]
          (register-entrypoint k i)
          (attach! {:target k :transform inc})))
      (let [p (load-plugin id)]
        (attach! p)
        (attach! p :child))
      (is (= 1 (entrypoint-value :root)))
      (is (= 11 (entrypoint-value :child)))
      (is (= {:id id :detached? true} (detach-plugin! id)))
      (is (= 0 (entrypoint-value :root)))
      (is (thrown? clojure.lang.ExceptionInfo (entrypoint-value :child)))
      (is (false? (:attached? (first (filter #(= id (:id %)) (list-plugins)))))))
    ;; With cascade: same-ID handles do NOT throw "Unknown attachment"; external dependents cascade cleanly
    (let [{:keys [register-entrypoint load-plugin register-plugin! attach! detach-plugin! define-plugin!
                  entrypoint-value list-plugins list-plugin-entries]} (application)]
      (register-entrypoint :root 0)
      (let [p (load-plugin id)]
        (attach! p)
        (attach! p :child))
      (register-plugin! ext-id)
      (is (= 22 (entrypoint-value :child)))
      ;; Non-cascading still rejects because ext-id targets :child
      (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Owned entrypoints have attachments"
                            (detach-plugin! id {:cascade? false})))
      (is (= 22 (entrypoint-value :child)))
      ;; Cascading retires both handles of id AND ext-id in one quiescence pass
      (is (= {:id id :detached? true} (detach-plugin! id {:cascade? true})))
      (is (= 0 (entrypoint-value :root)))
      (is (every? #(false? (:attached? %)) (list-plugins)))
      (is (every? #(false? (:attached? %)) (list-plugin-entries)))
      ;; Cascaded ext-id can be cleanly redefined in memory afterward
      (is (= :memory (:origin (define-plugin! ext-id "{:provides {:ext/redefined 99}}"))))
      (is (= 99 (entrypoint-value :ext/redefined))))))

(deftest round1-cross-origin-state-consistency
  ;; P1-3: atomic, symmetric origin transitions across reload-plugin-source!, define-plugin!,
  ;; load-definition (cache-miss & cache-hit), and plugin-checkpoint restore!.
  (let [id "cordis/plugins/origin-flip"
        disk-v1 "{:provides {:origin/val :disk-v1}}"
        disk-v2 "{:provides {:origin/val :disk-v2}}"
        mem-v1 "{:provides {:origin/val :mem-v1}}"
        mem-v2 "{:provides {:origin/val :mem-v2}}"]
    ;; (a) reload-plugin-source! on an attached :file plugin transitions cleanly to :memory
    (let [disk-file (write-plugin! "origin-flip.clj" '{:provides {:origin/val :disk-v1}})
          {:keys [register-plugin! reload-plugin-source! reload-plugin! load-plugin
                  plugin-checkpoint plugin-source list-plugins list-plugin-entries entrypoint-value]} (application)]
      (register-plugin! id)
      (is (= :disk-v1 (entrypoint-value :origin/val)))
      (is (nil? (plugin-checkpoint id)))
      (let [res (reload-plugin-source! id mem-v1)]
        (is (= {:id id :origin :memory :revision 2} res)))
      (is (= :mem-v1 (entrypoint-value :origin/val)))
      (is (some? (plugin-checkpoint id)))
      (is (= mem-v1 (plugin-source id)))
      (is (= :mem-v1 (get-in (load-plugin id) [:provides :origin/val])))
      (let [lp (first (filter #(= id (:id %)) (list-plugins)))
            lpe (first (filter #(= id (:id %)) (list-plugin-entries)))]
        (is (= :memory (:origin lp)))
        (is (nil? (:file lp)))
        (is (= 2 (:revision lp)))
        (is (= :memory (:origin lpe)))
        (is (nil? (:file lpe))))
      ;; Modifying disk file and calling reload-plugin! must NOT revert memory plugin to disk
      (spit disk-file disk-v2 :encoding "UTF-8")
      (reload-plugin! id)
      (is (= :mem-v1 (entrypoint-value :origin/val)))
      (is (= :memory (:origin (first (filter #(= id (:id %)) (list-plugin-entries)))))))

    ;; (b) register-plugin! -> detach-plugin! -> define-plugin! clears stale :file and :definitions
    (let [_ (write-plugin! "origin-flip.clj" '{:provides {:origin/val :disk-v1}})
          {:keys [register-plugin! detach-plugin! define-plugin! load-plugin list-plugins
                  list-plugin-entries plugin-source plugin-checkpoint entrypoint-value]} (application)]
      (register-plugin! id)
      (detach-plugin! id)
      (define-plugin! id mem-v1)
      (is (= :mem-v1 (entrypoint-value :origin/val)))
      (is (= mem-v1 (plugin-source id)))
      (is (= :mem-v1 (get-in (load-plugin id) [:provides :origin/val])))
      (let [lp (first (filter #(= id (:id %)) (list-plugins)))
            lpe (first (filter #(= id (:id %)) (list-plugin-entries)))]
        (is (= :memory (:origin lp)))
        (is (nil? (:file lp)))
        (is (= :memory (:origin lpe)))
        (is (nil? (:file lpe))))
      ;; register-plugin! while attached as :memory fails with :conflict instead of mixing origins
      (let [err (try (register-plugin! id) nil (catch clojure.lang.ExceptionInfo e (ex-data e)))]
        (is (= :conflict (:reason err))))

      ;; (c) detach-plugin! -> register-plugin! cleanly restores :origin :file and clears :source/:descriptor
      (detach-plugin! id)
      (register-plugin! id)
      (is (= :disk-v1 (entrypoint-value :origin/val)))
      (is (nil? (plugin-checkpoint id)))
      (is (str/includes? (plugin-source id) ":disk-v1"))
      (let [lp (first (filter #(= id (:id %)) (list-plugins)))
            lpe (first (filter #(= id (:id %)) (list-plugin-entries)))]
        (is (nil? (:origin lp)))
        (is (string? (:file lp)))
        (is (= :file (:origin lpe)))
        (is (string? (:file lpe)))))

    ;; (d) plugin-checkpoint restore! after switching id to disk resets :origin :memory and clears :file
    (let [_ (write-plugin! "origin-flip.clj" '{:provides {:origin/val :disk-v1}})
          {:keys [define-plugin! detach-plugin! register-plugin! plugin-checkpoint
                  reload-plugin! plugin-source list-plugins list-plugin-entries entrypoint-value]} (application)]
      (define-plugin! id mem-v1)
      (let [restore! (plugin-checkpoint id)]
        (is (fn? restore!))
        (detach-plugin! id)
        (register-plugin! id)
        (is (= :disk-v1 (entrypoint-value :origin/val)))
        (restore!)
        (is (= :mem-v1 (entrypoint-value :origin/val)))
        (is (= mem-v1 (plugin-source id)))
        (let [lp (first (filter #(= id (:id %)) (list-plugins)))
              lpe (first (filter #(= id (:id %)) (list-plugin-entries)))]
          (is (= :memory (:origin lp)))
          (is (nil? (:file lp)))
          (is (= :memory (:origin lpe)))
          (is (nil? (:file lpe))))
        ;; Subsequent reload-plugin! reloads memory source instead of reverting to disk
        (reload-plugin! id)
        (is (= :mem-v1 (entrypoint-value :origin/val)))
        (is (= :memory (:origin (first (filter #(= id (:id %)) (list-plugin-entries)))))))
      ;; (e) memory -> reload-plugin-source! -> checkpoint restore stays consistent
      (let [{:keys [define-plugin! reload-plugin-source! plugin-checkpoint entrypoint-value]} (application)]
        (define-plugin! id mem-v1)
        (let [restore! (plugin-checkpoint id)]
          (reload-plugin-source! id mem-v2)
          (is (= :mem-v2 (entrypoint-value :origin/val)))
          (restore!)
          (is (= :mem-v1 (entrypoint-value :origin/val))))))))

(deftest round1-startup-reload-during-run
  ;; P1-4: reloading cordis/plugins/startup during :app/run must NOT re-enter
  ;; plugin registration.
  (let [test-dir (.getParentFile (io/file (io/resource "cordis_file_test.clj")))
        shipped-plugins (io/file test-dir "../plugins")]
    (write-plugin! "reloader.clj"
      '{:target :app/run
        :transform (fn [previous]
                     (fn [{:keys [args reload-plugin!] :as context}]
                       (cordis-file-test/*event!* :reloading)
                       (reload-plugin! "cordis/plugins/startup")
                       (cordis-file-test/*event!* [:run args])
                       (previous context)))})
    ;; With non-empty app args (previously crashed with "Expected a cordis/plugins/ ID")
    (let [app (cordis/application {:plugin-path [shipped-plugins *plugin-dir*]})
          events (atom [])]
      (binding [*event!* #(swap! events conj %)]
        (is (= 0 (main/run app "cordis/plugins/startup"
                           ["cordis/plugins/reloader" "--" "app-arg-1" "app-arg-2"])))
        (is (= [:reloading [:run ["app-arg-1" "app-arg-2"]]] @events))))
    ;; With empty app args (previously re-ran startup registration)
    (let [app (cordis/application {:plugin-path [shipped-plugins *plugin-dir*]})
          events (atom [])]
      (binding [*event!* #(swap! events conj %)]
        (is (= 0 (main/run app "cordis/plugins/startup"
                           ["cordis/plugins/reloader" "--"])))
        (is (= [:reloading [:run []]] @events))))))

(deftest round1-reload-plugin-toctou-and-option-validation
  ;; P2-5: concurrent reload-plugin! serializes cleanly under commit! without stale :expected-revision
  ;; or pre-lock origin mismatch.
  (let [id "cordis/plugins/authored/race"
        {:keys [define-plugin! reload-plugin-source! reload-plugin! entrypoint-value]} (application)
        entered (promise)
        release (promise)]
    (define-plugin! id "{:provides {:race/v 1}}")
    (let [f1 (future
               (binding [*event!* (fn [_]
                                    (deliver entered true)
                                    (when (= :timeout (deref release 5000 :timeout))
                                      (throw (ex-info "timed out" {}))))]
                 (reload-plugin-source! id
                   "(cordis-file-test/*event!* :hold) {:provides {:race/v 2}}"
                   {:expected-revision 1})))]
      (try
        (is (= true (deref entered 5000 :timeout)))
        ;; f2 starts while f1 holds the lock and @snapshot still shows revision 1
        (let [f2 (future (reload-plugin! id))]
          (Thread/sleep 50)
          (deliver release true)
          (let [r1 (deref f1 5000 :timeout)
                r2 (deref f2 5000 :timeout)]
            (is (= 2 (:revision r1)))
            (is (= 3 (:revision r2)))
            (is (= 2 (entrypoint-value :race/v)))))
        (finally (deliver release true)))))

  ;; P2-5b: reload-plugin! racing against define-plugin! observes the newly defined :memory plugin
  (let [id "cordis/plugins/authored/race-define"
        {:keys [define-plugin! reload-plugin! entrypoint-value]} (application)
        entered (promise)
        release (promise)]
    (let [f1 (future
               (binding [*event!* (fn [_]
                                    (deliver entered true)
                                    (when (= :timeout (deref release 5000 :timeout))
                                      (throw (ex-info "timed out" {}))))]
                 (define-plugin! id "(cordis-file-test/*event!* :hold) {:provides {:race/d 42}}")))]
      (try
        (is (= true (deref entered 5000 :timeout)))
        (let [f2 (future (reload-plugin! id))]
          (Thread/sleep 50)
          (deliver release true)
          (is (= 1 (:revision (deref f1 5000 :timeout))))
          (is (= 2 (:revision (deref f2 5000 :timeout))))
          (is (= 42 (entrypoint-value :race/d))))
        (finally (deliver release true)))))

  ;; P3-11: reload-plugin-source! validates option keys and :expected-revision type
  (let [id "cordis/plugins/authored/opts-check"
        {:keys [define-plugin! reload-plugin-source! entrypoint-value]} (application)]
    (define-plugin! id "{:provides {:opts/v 1}}")
    ;; Unknown option key rejected instead of silently ignoring optimistic lock
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Unexpected options"
                          (reload-plugin-source! id "{:provides {:opts/v 2}}" {:expected_revision 99})))
    ;; Non-map opts rejected
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Unexpected options"
                          (reload-plugin-source! id "{:provides {:opts/v 2}}" [:expected-revision 1])))
    ;; Non-integer :expected-revision throws structured ex-info (not raw ClassCastException)
    (doseq [bad ["1" :one 1.5 true {}]]
      (let [err (try (reload-plugin-source! id "{:provides {:opts/v 2}}" {:expected-revision bad})
                     nil
                     (catch clojure.lang.ExceptionInfo e (ex-data e)))]
        (is (= :invalid-option (:reason err)) (str "Expected :invalid-option for " (pr-str bad)))))
    ;; Valid integer types (int, BigInt, huge BigInt) work cleanly
    (is (= :revision-conflict
           (:reason (try (reload-plugin-source! id "{:provides {:opts/v 2}}"
                                                {:expected-revision 999999999999999999999999N})
                         nil
                         (catch clojure.lang.ExceptionInfo e (ex-data e))))))
    (is (= 2 (:revision (reload-plugin-source! id "{:provides {:opts/v 2}}" {:expected-revision (int 1)}))))
    (is (= 3 (:revision (reload-plugin-source! id "{:provides {:opts/v 3}}" {:expected-revision 2N}))))
    (is (= 3 (entrypoint-value :opts/v)))))

(deftest round1-multi-handle-reload-transitive-legacy-target
  ;; P2-6: multi-handle reload where an external fiber {:requires #{:gate} :provides {:ext-ep 10}}
  ;; is temporarily suspended because handle h1 of plugin id supplies :gate while h2 targets :ext-ep.
  (let [id "cordis/plugins/trans-legacy"]
    ;; (a) Omitting :gate must fail with :inactive instead of silently leaving legacy h2 :inactive
    (let [{:keys [register-entrypoint load-plugin attach! reload-plugin! entrypoint-value]} (application)]
      (register-entrypoint :root 0)
      (attach! {:requires #{:gate} :provides {:ext-ep 10}})
      (write-plugin! "trans-legacy.clj"
        '{:target :root :transform inc
          :install (fn [reg] (try (reg :gate true) (catch clojure.lang.ExceptionInfo _ nil)))})
      (let [p (load-plugin id)]
        (attach! p)
        (attach! p :ext-ep))
      (is (= 1 (entrypoint-value :root)))
      (is (= 11 (entrypoint-value :ext-ep)))
      (write-plugin! "trans-legacy.clj" '{:target :root :transform inc})
      (let [err (try (reload-plugin! id) nil (catch clojure.lang.ExceptionInfo e (ex-data e)))]
        (is (= :inactive (:reason err)))
        (is (= :ext-ep (:name err))))
      (is (= 11 (entrypoint-value :ext-ep))))

    ;; (b) Switching from declarative to legacy while renewing :gate must succeed
    (let [{:keys [register-entrypoint load-plugin attach! reload-plugin! entrypoint-value]} (application)]
      (register-entrypoint :root 0)
      (attach! {:requires #{:gate} :provides {:ext-ep 10}})
      (write-plugin! "trans-legacy.clj"
        '{:requires #{} :target :root :transform inc
          :install (fn [reg] (try (reg :gate true) (catch clojure.lang.ExceptionInfo _ nil)))})
      (let [p (load-plugin id)]
        (attach! p)
        (attach! p :ext-ep))
      (is (= 11 (entrypoint-value :ext-ep)))
      (write-plugin! "trans-legacy.clj"
        '{:target :root :transform #(+ % 5)
          :install (fn [reg] (try (reg :gate true) (catch clojure.lang.ExceptionInfo _ nil)))})
      (reload-plugin! id)
      (is (= 5 (entrypoint-value :root)))
      (is (= 15 (entrypoint-value :ext-ep))))))

(deftest round1-runtime-xdg-data-home-and-settings-lock
  ;; P2-7: runtimes/command.clj rejects relative XDG_DATA_HOME per XDG spec
  (let [test-dir (.getParentFile (io/file (io/resource "cordis_file_test.clj")))
        shipped-plugins (io/file test-dir "../plugins")
        {:keys [register-plugin! entrypoint-value]} (cordis/application {:plugin-path [shipped-plugins]})]
    (register-plugin! "cordis/plugins/runtimes/command")
    (let [default-root (entrypoint-value :runtime/default-root)]
      (is (= (io/file "/Users/alice/.local/share/cordis/runtimes")
             (default-root {:os-name "Mac OS X" :xdg-data-home "relative/dir" :user-home "/Users/alice"})))
      (is (= (io/file "/opt/xdg/cordis/runtimes")
             (default-root {:os-name "Linux" :xdg-data-home "/opt/xdg" :user-home "/Users/alice"})))))

  ;; P2-8: settings.clj derives sibling lock filename from the target basename and fsyncs before rename
  (let [test-dir (.getParentFile (io/file (io/resource "cordis_file_test.clj")))
        shipped-plugins (.getCanonicalFile (io/file test-dir "../plugins"))
        custom-file (io/file *plugin-dir* "custom-app.edn")
        expected-lock (io/file *plugin-dir* "custom-app.edn.lock")
        legacy-lock (io/file *plugin-dir* "settings.edn.lock")
        java-bin (str (io/file (System/getProperty "java.home") "bin/java"))
        cp (System/getProperty "java.class.path")
        expr (str "(require '[cordis :as c])"
                  "(let [{:keys [register-plugin! entrypoint-value]} "
                  "(c/application {:plugin-path [" (pr-str (str shipped-plugins)) "]})]"
                  "(register-plugin! \"cordis/plugins/settings\")"
                  "((entrypoint-value :settings/set!) [:ui :theme] :dark)"
                  "(let [v ((entrypoint-value :settings/get) {:entrypoint-value entrypoint-value})]"
                  "  (when-not (= :dark (get-in v [:ui :theme])) (System/exit 2))))")
        pb (doto (ProcessBuilder. ^java.util.List [java-bin "-cp" cp "clojure.main" "-e" expr])
             (.redirectErrorStream true))]
    (.put (.environment pb) "CORDIS_SETTINGS_FILE" (str custom-file))
    (let [proc (.start pb)
          out (slurp (.getInputStream proc) :encoding "UTF-8")
          code (.waitFor proc)]
      (is (= 0 code) out)
      (is (.isFile custom-file))
      (is (.isFile expected-lock))
      (is (not (.exists legacy-lock)))
      (is (= {:ui {:theme :dark}} (edn/read-string (slurp custom-file :encoding "UTF-8")))))))

(deftest round2-load-plugin-toctou-cross-origin-attach-and-options
  ;; R2-P1 (a): concurrent load-plugin + define-plugin! when disk file exists must not overwrite :memory entry
  (let [id "cordis/plugins/r2-race-disk"
        _ (write-plugin! "r2-race-disk.clj" '{:provides {:r2/v :disk}})
        {:keys [define-plugin! load-plugin reload-plugin! plugin-checkpoint plugin-source
                list-plugin-entries entrypoint-value]} (application)
        entered (promise)
        release (promise)
        mem-src "(cordis-file-test/*event!* :hold) {:provides {:r2/v :mem}}"]
    (let [f1 (future
               (binding [*event!* (fn [_]
                                    (deliver entered true)
                                    (when (= :timeout (deref release 5000 :timeout))
                                      (throw (ex-info "timed out" {}))))]
                 (define-plugin! id mem-src)))]
      (try
        (is (= true (deref entered 5000 :timeout)))
        (let [f2 (future (load-plugin id))]
          (Thread/sleep 50)
          (deliver release true)
          (is (= 1 (:revision (deref f1 5000 :timeout))))
          (let [loaded (deref f2 5000 :timeout)]
            (is (= :mem (get-in loaded [:provides :r2/v]))))
          (is (= :mem (entrypoint-value :r2/v)))
          (is (= :memory (:origin (first (filter #(= id (:id %)) (list-plugin-entries))))))
          (is (some? (plugin-checkpoint id)))
          (is (= mem-src (plugin-source id)))
          (reload-plugin! id)
          (is (= :mem (entrypoint-value :r2/v))))
        (finally (deliver release true)))))

  ;; R2-P1 (b): concurrent load-plugin + define-plugin! for memory-only plugin (no disk file)
  (let [id "cordis/plugins/r2-race-mem-only"
        {:keys [define-plugin! load-plugin entrypoint-value]} (application)
        entered (promise)
        release (promise)]
    (let [f1 (future
               (binding [*event!* (fn [_]
                                    (deliver entered true)
                                    (when (= :timeout (deref release 5000 :timeout))
                                      (throw (ex-info "timed out" {}))))]
                 (define-plugin! id "(cordis-file-test/*event!* :hold) {:provides {:r2/only 99}}")))]
      (try
        (is (= true (deref entered 5000 :timeout)))
        (let [f2 (future (load-plugin id))]
          (Thread/sleep 50)
          (deliver release true)
          (is (= 1 (:revision (deref f1 5000 :timeout))))
          (is (= 99 (get-in (deref f2 5000 :timeout) [:provides :r2/only])))
          (is (= 99 (entrypoint-value :r2/only))))
        (finally (deliver release true)))))

  ;; R2-P1 (c): concurrent load-plugin + plugin-checkpoint restore! preserves :origin :memory
  (let [id "cordis/plugins/r2-race-restore"
        _ (write-plugin! "r2-race-restore.clj" '{:provides {:r2/res :disk}})
        {:keys [define-plugin! detach-plugin! plugin-checkpoint load-plugin
                list-plugin-entries entrypoint-value]} (application)]
    (define-plugin! id "{:provides {:r2/res :mem}}")
    (let [restore! (plugin-checkpoint id)]
      (detach-plugin! id)
      (let [f1 (future (restore!))
            f2 (future (load-plugin id))]
        (deref f1 5000 :timeout)
        (deref f2 5000 :timeout)
        ;; Even if load-plugin ran first before restore!, once restore! completes origin is :memory;
        ;; and if restore! ran first, load-plugin must not clobber :memory back to :file.
        (is (= :mem (entrypoint-value :r2/res)))
        (is (= :memory (:origin (first (filter #(= id (:id %)) (list-plugin-entries)))))))))

  ;; R2-P2: attach! rejects cross-origin descriptor while preserving cross-app attach!
  (let [id "cordis/plugins/r2-origin-guard"]
    (write-plugin! "r2-origin-guard.clj" '{:provides {:r2/og :disk}})
    (let [{:keys [load-plugin define-plugin! detach-plugin! attach! reload-plugin!
                  entrypoint-value]} (application)
          p-file (load-plugin id)]
      (define-plugin! id "{:provides {:r2/og :mem}}")
      ;; (a) Attaching disk descriptor while :memory is active fails with :conflict
      (is (= :conflict (:reason (try (attach! p-file) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))))
      ;; (b) Attaching stale disk descriptor after detaching :memory also fails with :conflict
      (detach-plugin! id)
      (is (= :conflict (:reason (try (attach! p-file) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))))
      ;; (c) Cross-app attach! of non-app-bound disk descriptor into fresh app succeeds
      (let [other (application)]
        ((:attach! other) p-file)
        (is (= :disk ((:entrypoint-value other) :r2/og)))))
    ;; (d) Reverse direction: stale :memory descriptor rejected after switching id to :file
    (let [{:keys [define-plugin! load-plugin detach-plugin! register-plugin! attach! reload-plugin!]} (application)]
      (define-plugin! id "{:provides {:r2/og :mem}}")
      (let [p-mem (load-plugin id)]
        (detach-plugin! id)
        (register-plugin! id)
        (is (= :conflict (:reason (try (attach! p-mem) nil (catch clojure.lang.ExceptionInfo e (ex-data e))))))
        (reload-plugin! id))))

  ;; R2-P3: detach-plugin! rejects false, define-plugin! validates opts, plugin-checkpoint returns nil when detached
  (let [id "cordis/plugins/r2-opts"
        {:keys [define-plugin! detach-plugin! plugin-checkpoint]} (application)]
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Unexpected options"
                          (define-plugin! id "{:provides {:r2/o 1}}" {:unknown true})))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Unexpected options"
                          (define-plugin! id "{:provides {:r2/o 1}}" false)))
    (define-plugin! id "{:provides {:r2/o 1}}" {})
    (is (fn? (plugin-checkpoint id)))
    (is (thrown-with-msg? clojure.lang.ExceptionInfo #"Unexpected options"
                          (detach-plugin! id false)))
    (detach-plugin! id nil)
    (is (nil? (plugin-checkpoint id)) "Detached plugin must return nil from plugin-checkpoint"))

  ;; P1-5: plugin-checkpoint preserves explicit :target / :placement override after detach!
  (let [id "cordis/plugins/p15-ckpt-placement"
        {:keys [register-entrypoint define-plugin! detach-plugin! plugin-checkpoint entrypoint-value]} (application)]
    (register-entrypoint :p15/default 10)
    (register-entrypoint :p15/placed 100)
    (define-plugin! id "{:target :p15/default :transform #(+ % 7)}" {:target :p15/placed})
    (is (= 10 (entrypoint-value :p15/default)))
    (is (= 107 (entrypoint-value :p15/placed)))
    (let [restore! (plugin-checkpoint id)]
      (detach-plugin! id)
      (is (= 100 (entrypoint-value :p15/placed)))
      (restore!)
      (is (= 10 (entrypoint-value :p15/default))
          "Checkpoint restore after detach must NOT fall back to :default target")
      (is (= 107 (entrypoint-value :p15/placed))
          "Checkpoint restore after detach must preserve original :override placement")))

  ;; Round 2: partial-detach plugin-checkpoint restore preserves multiplicity and live gen-ns
  (let [id "cordis/plugins/r2-ckpt-multi"
        {:keys [register-entrypoint define-plugin! load-plugin attach! detach! detach-plugin!
                plugin-checkpoint entrypoint-value]} (application)]
    (register-entrypoint :r2/a 10)
    (register-entrypoint :r2/b 20)
    (define-plugin! id "{:target :r2/a :transform #(+ % 5)}")
    (let [desc (load-plugin id)
          h-b (attach! desc :r2/b)
          restore! (plugin-checkpoint id)]
      (is (= 15 (entrypoint-value :r2/a)))
      (is (= 25 (entrypoint-value :r2/b)))
      ;; Partial detach: remove only :r2/b placement
      (detach! h-b)
      (is (= 15 (entrypoint-value :r2/a)))
      (is (= 20 (entrypoint-value :r2/b)))
      ;; Restore must bring back :r2/b while preserving :r2/a
      (restore!)
      (is (= 15 (entrypoint-value :r2/a)))
      (is (= 25 (entrypoint-value :r2/b)))
      ;; Full detach reclaims gen-ns -> restore re-evaluates into a live gen-ns and restores BOTH
      (detach-plugin! id)
      (is (= 10 (entrypoint-value :r2/a)))
      (is (= 20 (entrypoint-value :r2/b)))
      (restore!)
      (is (= 15 (entrypoint-value :r2/a)))
      (is (= 25 (entrypoint-value :r2/b)))
      (let [restored-ns (:cordis/gen-ns (meta (load-plugin id)))]
        (is (some? (find-ns restored-ns))
            "Restored descriptor after full detach must have a live generation namespace")))))
