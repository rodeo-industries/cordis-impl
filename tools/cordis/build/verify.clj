(ns cordis.build.verify
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [clojure.xml :as xml]
            [cordis.build.common :as build]
            [cordis.build.package :as package])
  (:import [java.io ByteArrayOutputStream File]
           [java.nio.file Files]
           [java.util Arrays Locale]
           [java.util.regex Pattern]
           [java.util.zip ZipFile]))

(def verify-dir (io/file build/proofs "bindings/core"))
(def source-dir (io/file build/project "src"))
(def ^File runtime (io/file source-dir "cordis/core.clj"))
(def clj ["clojure" "-Srepro"])
(def theorems ["Bridge" "Soundness" "Exactness" "ProgramGC"])
(def ^:private path-sep-pattern (re-pattern (Pattern/quote File/pathSeparator)))

(defn- windows-os?
  ([] (windows-os? (System/getProperty "os.name")))
  ([os-name]
   (and (string? os-name)
        (str/starts-with? (.toLowerCase ^String os-name Locale/ROOT) "windows"))))

(defn- find-on-path [names]
  (let [path-env (or (System/getenv "PATH") (System/getenv "Path") "")
        dirs (str/split path-env path-sep-pattern)]
    (some (fn [dir]
            (when-not (str/blank? dir)
              (some (fn [name]
                      (let [f (io/file dir name)]
                        (when (.isFile f) (.getAbsolutePath f))))
                    names)))
          dirs)))

(defn- ps-quote [arg]
  (str "'" (str/replace (str arg) "'" "''") "'"))

(defn- clojure-cmd [args]
  (if (windows-os?)
    (let [full-args (cons "-Srepro" (map str args))]
      (if-let [exe (find-on-path ["clojure.exe"])]
        (into [exe] full-args)
        (let [target (or (find-on-path ["clojure.cmd" "clojure.bat"]) "clojure")
              ps (or (find-on-path ["pwsh.exe" "powershell.exe"]) "powershell.exe")]
          [ps "-NoProfile" "-NonInteractive" "-Command"
           (str "& " (ps-quote target) " " (str/join " " (map ps-quote full-args)))])))
    (into clj args)))

(defn- java-executable []
  (io/file (System/getProperty "java.home")
           (if (windows-os?) "bin/java.exe" "bin/java")))

(defn- isolated-java-env [empty-dir]
  (let [base {"PATH" (str empty-dir) "CLASSPATH" nil "ELAN_HOME" nil "LEAN_PATH" nil
              "JDK_JAVA_OPTIONS" nil "_JAVA_OPTIONS" nil "JAVA_TOOL_OPTIONS" nil}]
    (if (windows-os?)
      (let [sys-root (or (System/getenv "SystemRoot") (System/getenv "WINDIR"))
            win-dir (or (System/getenv "WINDIR") sys-root)]
        (cond-> base
          sys-root (assoc "SystemRoot" sys-root)
          win-dir (assoc "WINDIR" win-dir)))
      base)))

(defn- jar-version [jar]
  (with-open [zip (ZipFile. ^File jar)]
    (build/require! (= (sort ["cordis/core.clj" "LICENSE" package/pom-name])
                       (sort (map #(.getName ^java.util.zip.ZipEntry %) (enumeration-seq (.entries zip)))))
                    "Unexpected JAR contents")
    (with-open [source (.getInputStream zip (.getEntry zip "cordis/core.clj"))]
      (let [bytes (ByteArrayOutputStream.)]
        (io/copy source bytes)
        (build/require! (Arrays/equals (Files/readAllBytes (.toPath runtime)) (.toByteArray bytes))
                        "Packaged kernel differs from verified source")))
    (with-open [pom (.getInputStream zip (.getEntry zip package/pom-name))]
      (let [deps (mapcat #(package/children % :dependency) (package/children (xml/parse pom) :dependencies))]
        (build/require! (= [["org.clojure" "clojure"]]
                           (mapv #(mapv (partial package/element-text %) [:groupId :artifactId]) deps))
                        "The POM must declare only the Clojure dependency")
        (package/element-text (first deps) :version)))))

(defn- classpath [dir options]
  (let [output (build/run dir (clojure-cmd (conj (vec options) "-Spath")) {:capture? true})]
    (if (str/blank? output)
      []
      (mapv #(build/resolve-file dir %) (str/split output path-sep-pattern)))))

(defn- check-jar! [tmp]
  (build/require! (= [runtime] (build/files-under source-dir)) "Unexpected runtime sources")
  (let [jar (package/package! (io/file tmp "core.jar"))
        bare {:paths [] :deps {'org.clojure/clojure {:mvn/version (jar-version jar)}}}
        bare-deps (io/file tmp "bare-deps.edn")
        _ (spit bare-deps (str (pr-str bare) "\n") :encoding "UTF-8")
        libs (classpath tmp ["-Sdeps" (str bare-deps)])
        expected (conj (set libs) source-dir)
        empty-dir (io/file tmp "empty-path")
        tests (io/file tmp "test")
        test-src (io/file build/project "test")]
    (doseq [base [build/project build/root]]
      (build/require! (= expected (set (classpath base []))) (str "Unexpected runtime classpath in " base)))
    (doseq [file (build/files-under test-src)]
      (let [dest (io/file tests (build/relative-name test-src file))]
        (io/make-parents dest)
        (io/copy file dest)))
    (Files/createDirectory (.toPath empty-dir) (make-array java.nio.file.attribute.FileAttribute 0))
    (build/run empty-dir [(java-executable)
                          "-cp" (str/join File/pathSeparator (concat [jar tests] libs))
                          "clojure.main" "-m" "cordis.core-test"]
               {:env (isolated-java-env empty-dir)})
    (println "Packaged runtime passed with an empty PATH.")))

(defn- reflect! [source dest rejection]
  (build/run build/project (clojure-cmd ["-M:proof-source" source dest]) {:rejection rejection}))

(defn- compile! [name ^File source dest paths rejection]
  (build/run build/proofs ["lean" "--trust=0" (str "--root=" (.getParent source))
                           "-DautoImplicit=false" "-DwarningAsError=true" "-o"
                           (io/file dest (str name ".olean")) source]
             {:env {"LEAN_PATH" (str/join File/pathSeparator (cons dest paths))}
              :rejection rejection}))

;; Each fixture names the first boundary that must reject the change.
(def mutations
  [["leave while targeted" "(phase? row :active) (not (target? (:fibers state) row (:view row)))"
    "(phase? row :active) (target? (:fibers state) row (:view row))" "Soundness"]
   ["forget the birth on undo" "(if (= stamp (:birth (get rows owner))) (assoc-in rows [owner :retired?] true) rows)"
    "(assoc-in rows [owner :retired?] true)" "Bridge"]
   ["lose the provision inverse" "[:restrict actor k] [:value x]" "[:unit] [:value x]" "Soundness"]
   ["disable Begin on a valid view" "(valid-view? param) (target? (:fibers state) row param)"
    "(not (valid-view? param)) (target? (:fibers state) row param)" "Exactness"]
   ["expose a private rule helper" "(defn- move " "(defn move " :reader]
   ["add an unmodeled rule" "(case rule\n    :insert" "(case rule\n    :reset {}\n    :insert" :reader]
   ["use a vector as a truthy guard" "(removable? state actor row)" "[removable? state actor row]" :reader]
   ["drop the keyword guard on insertable?" "(and (keyword? name) (valid-component? c)"
    "(and (valid-component? c)" "Bridge"]
   ["drop the component guard on insertable?" "(and (keyword? name) (valid-component? c)"
    "(and (keyword? name)" "Bridge"]
   ["forget to update :provided on erase" "(reduce disj (:provided state) (:provides (:component row)))"
    "(:provided state)" :reader]
   ["forget to update :relied-by on begin" "(add-reliers (:relied-by state) actor (:requires (:component row)) param)"
    "(:relied-by state)" :reader]
   ["forget to update :children on plant" "(if parent (add-rel (:children state) parent name) (:children state))"
    "(:children state)" :reader]])

(defn- lean-file [dir name] (io/file dir (str name ".lean")))

(defn- check-mutation! [dir original paths [label old new boundary]]
  (let [changed (io/file dir "core.clj")
        source (lean-file dir "Source")]
    (build/require! (= 1 (count (re-seq (re-pattern (Pattern/quote old)) original)))
                    (str "Update the mutation fixture for " label))
    (io/make-parents changed)
    (spit changed (str/replace original old new) :encoding "UTF-8")
    (reflect! changed source (when (= :reader boundary) ["Untranslated Cordis form"]))
    (when-not (= :reader boundary)
      (compile! "Source" source dir paths nil)
      (doseq [name (concat (take-while #(not= boundary %) theorems) [boundary])]
        (let [file (lean-file verify-dir name)]
          (compile! name file dir paths (when (= boundary name) [(str file ":") "error"])))))
    (println "Rejected mutation at" boundary "-" label)))

(defn- lean-path-cmd []
  (if (windows-os?)
    ["lake" "env" (or (find-on-path ["pwsh.exe" "powershell.exe"]) "powershell.exe")
     "-NoProfile" "-NonInteractive" "-Command"
     "[Console]::Out.WriteLine([Environment]::GetEnvironmentVariable('LEAN_PATH'))"]
    ["lake" "env" "printenv" "LEAN_PATH"]))

(defn- verify! [tmp mutations?]
  (check-jar! tmp)
  (build/run build/proofs ["lake" "build" "Cordis.Repairs.GuardedHistory" "Cordis.AxiomAudit" "CordisHost.Program"])
  (let [lake-path (build/run build/proofs (lean-path-cmd) {:capture? true})
        paths [lake-path]
        source (lean-file tmp "Source")]
    (doseq [name ["Storage" "Captures" "Landing"]]
      (compile! name (lean-file verify-dir name) tmp paths nil))
    (reflect! runtime source nil)
    (compile! "Source" source tmp paths nil)
    (doseq [name theorems]
      (compile! name (lean-file verify-dir name) tmp paths nil))
    (when mutations?
      (let [original (str/replace (slurp runtime :encoding "UTF-8") "\r\n" "\n")]
        (doseq [[index mutation] (map-indexed vector mutations)]
          (check-mutation! (io/file tmp (str "mutation-" index)) original (cons tmp paths) mutation))))))

(defn -main [_ & args]
  (build/cli "Usage: proofs/bindings/core/check [--mutations]"
    (fn [options arguments] (and (= options arguments) (#{[] ["--mutations"]} arguments)))
    args
    (fn [flags] (build/with-work-dir "cordis-proof-" #(verify! % (seq flags))))))
