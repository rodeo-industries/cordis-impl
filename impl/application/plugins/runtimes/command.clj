;; Shared interpreters are selected once by the environment setup. Each tool
;; keeps its own importable packages alongside its executable.
(require '[clojure.java.io :as io]
         '[cordis.fs :as fs])
(import '[java.io File])

(defn- default-runtime-roots
  ([] (default-runtime-roots {:os-name (System/getProperty "os.name")
                              :runtime-home (System/getenv "CORDIS_RUNTIME_HOME")
                              :xdg-data-home (System/getenv "XDG_DATA_HOME")
                              :local-appdata (System/getenv "LOCALAPPDATA")
                              :user-home (System/getProperty "user.home")}))
  ([{:keys [os-name runtime-home xdg-data-home local-appdata user-home]}]
   (if-let [explicit (some-> runtime-home not-empty io/file)]
     [explicit]
     (if (fs/windows-os? os-name)
       (let [base-parts (fs/default-windows-local-base-parts
                          {:local-appdata local-appdata :user-home user-home})
             base (apply io/file base-parts)]
         [(io/file base "Cordis" "runtimes")
          (io/file base "Rodeo" "runtimes")])
       (let [data-parts (fs/default-data-dir-parts
                          {:os-name os-name :xdg-data-home xdg-data-home :user-home user-home})]
         [(apply io/file (conj data-parts "runtimes"))])))))

(defn- default-runtime-root
  ([] (default-runtime-root {:os-name (System/getProperty "os.name")
                             :runtime-home (System/getenv "CORDIS_RUNTIME_HOME")
                             :xdg-data-home (System/getenv "XDG_DATA_HOME")
                             :local-appdata (System/getenv "LOCALAPPDATA")
                             :user-home (System/getProperty "user.home")}))
  ([opts]
   (let [roots (default-runtime-roots opts)]
     (or (some #(when (.isDirectory ^File %) %) roots)
         (first roots)))))

(defn- candidate-files
  "Return candidate binary paths for `directory`/`name` under `root`.
  On Windows, native `.exe` binaries are strictly preferred over `.cmd`/`.bat`
  wrappers (which AppContainer `:enforce` rejects due to BatBadBut).
  `mode` is `:all`, `:exe-only`, or `:fallback-only`."
  ([^File root directory name windows?] (candidate-files root directory name windows? :all))
  ([^File root directory name windows? mode]
   (let [base (io/file root directory)
         bin-dir (io/file base "bin")]
     (if windows?
       (let [exes [(io/file bin-dir (str name ".exe"))
                   (io/file base (str name ".exe"))]
             fallbacks [(io/file bin-dir (str name ".cmd"))
                        (io/file base (str name ".cmd"))
                        (io/file bin-dir (str name ".bat"))
                        (io/file base (str name ".bat"))
                        (io/file bin-dir name)
                        (io/file base name)]]
         (case mode
           :exe-only exes
           :fallback-only fallbacks
           (into exes fallbacks)))
       [(io/file bin-dir name)
        (io/file base name)]))))

(defn- runnable-file? [^File file windows?]
  (and (.isFile file)
       (or windows? (.canExecute file))))

(defn- runtime-bin
  ([directory name] (runtime-bin directory name {}))
  ([directory name {:keys [root windows? exe-only?]}]
   (let [win? (if (some? windows?) (boolean windows?) (fs/windows-os?))
         roots (if root [(io/file root)] (default-runtime-roots))
         ;; On Windows, search native .exe across all candidate roots BEFORE falling back
         ;; to .cmd/.bat so a native Rodeo/Cordis .exe always beats a batch shim.
         exe-candidates (when win?
                          (mapcat #(candidate-files % directory name true :exe-only) roots))
         all-candidates (if win?
                          (if exe-only?
                            exe-candidates
                            (concat exe-candidates
                                    (mapcat #(candidate-files % directory name true :fallback-only) roots)))
                          (mapcat #(candidate-files % directory name false :all) roots))
         found (some #(when (runnable-file? % win?) (.getAbsoluteFile ^File %)) all-candidates)]
     (when-not found
       (throw (ex-info (str "Missing "
                            (if-let [^File first-cand (first all-candidates)]
                              (.getAbsoluteFile first-cand)
                              (str directory "/" name))
                            ". Run the runtime setup.")
                       {:tool-status "launch_error"})))
     (str found))))

{:provides {:runtime/resolve-bin runtime-bin
            :runtime/default-root default-runtime-root}
 :options {:runtime/resolve-bin {:accepts? ifn?}
           :runtime/default-root {:accepts? ifn?}}}
