(ns ^:no-doc cordis.plugin-files
  "Filesystem resolution, single-read SHA-256 verification, and isolated
  generation-namespace evaluation for the application plugin loader."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [cordis.fs :as fs])
  (:import [java.io BufferedInputStream ByteArrayOutputStream File StringReader]
           [java.nio ByteBuffer]
           [java.nio.charset CharacterCodingException CodingErrorAction StandardCharsets]
           [java.nio.file Files LinkOption OpenOption Path]
           [java.util.regex Pattern]))

(def ^:private id-prefix "cordis/plugins/")
(def ^:private follow-links (make-array LinkOption 0))
(def ^:private open-options (make-array OpenOption 0))
(def ^:private default-path-sep-pattern (re-pattern (Pattern/quote File/pathSeparator)))

(def default-max-source-bytes
  "Default streaming byte cap when reading plugin source files (2 MiB)."
  (* 2 1024 1024))

(defn check-path [dirs]
  (when-not (and (vector? dirs)
                 (every? #(or (string? %) (instance? File %) (instance? Path %)) dirs))
    (throw (ex-info "Expected a vector of plugin directories" {:plugin-path dirs}))))

(defn split-plugin-path
  ([path] (split-plugin-path path File/pathSeparator))
  ([path separator]
   (if (some? path)
     (str/split path
                (if (= separator File/pathSeparator)
                  default-path-sep-pattern
                  (re-pattern (Pattern/quote separator)))
                -1)
     [])))

(defn environment-path []
  (split-plugin-path (System/getenv "CORDIS_PLUGIN_PATH")))

(defn- relative-source [id]
  (when-not (and (string? id) (str/starts-with? id id-prefix))
    (throw (ex-info "Expected a cordis/plugins/ ID" {:plugin-id id})))
  (let [suffix (subs id (count id-prefix))]
    (when (or (some #{"" "." ".."} (str/split suffix #"/" -1)) (str/includes? suffix "\u0000"))
      (throw (ex-info "Invalid plugin path in ID" {:plugin-id id})))
    (str suffix ".clj")))

(defn- validate-max-source-bytes! ^long [max-bytes]
  (when-not (pos-int? max-bytes)
    (throw (ex-info "Expected a positive integer :max-source-bytes"
                    {:reason :invalid-option :max-source-bytes max-bytes})))
  (long max-bytes))

(defn- source-in [dir relative id]
  (let [root (fs/as-path dir)
        fs (.getFileSystem root)
        child (.getPath fs relative (make-array String 0))
        separator (.getSeparator fs)]
    (when (or (.getRoot child) (and (not= "/" separator) (str/includes? relative separator)))
      (throw (ex-info "Invalid plugin path in ID" {:plugin-id id})))
    (let [file (.resolve root child)]
      (when (Files/isRegularFile file follow-links)
        (.toRealPath file follow-links)))))

(defn resolve-file
  "Return the canonical Path for the first regular file matching the logical ID."
  [dirs id]
  (let [relative (relative-source id)]
    (or (some #(source-in % relative id) dirs)
        (throw (ex-info "Plugin file not found" {:plugin-id id :plugin-path dirs})))))

(defn validate-plugin-id
  "Validate a logical cordis/plugins/... ID without resolving it on disk."
  [id]
  (relative-source id)
  id)

(defn- decode-utf8-strict
  [^bytes raw source]
  (let [decoder (-> StandardCharsets/UTF_8
                    .newDecoder
                    (.onMalformedInput CodingErrorAction/REPORT)
                    (.onUnmappableCharacter CodingErrorAction/REPORT))]
    (try
      (str (.decode decoder (ByteBuffer/wrap raw)))
      (catch CharacterCodingException cause
        (throw (ex-info (str "Invalid UTF-8 encoding in plugin source " source)
                        {:reason :invalid-utf8 :file (str source)}
                        cause))))))

(defn- read-bounded-bytes
  ^bytes [^Path file ^long max-bytes]
  (let [buf (byte-array 8192)
        out (ByteArrayOutputStream.)]
    (with-open [in (BufferedInputStream. (Files/newInputStream file open-options))]
      (loop [total (long 0)]
        (let [n (.read in buf)]
          (if (neg? n)
            (.toByteArray out)
            (let [next-total (+ total n)]
              (when (> next-total max-bytes)
                (throw (ex-info (str "Plugin source file exceeds maximum size (" max-bytes " bytes): " file)
                                {:reason :source-too-large
                                 :max-source-bytes max-bytes
                                 :file (str file)})))
              (.write out buf 0 n)
              (recur next-total))))))))

(defn read-source-file
  "Single-read exact bytes of a plugin file with streaming byte cap
  `:max-source-bytes` (default `default-max-source-bytes`, 2 MiB), strictly
  decode as UTF-8, and return {:file :source-str :digest}."
  ([source] (read-source-file source {}))
  ([source {:keys [max-source-bytes] :or {max-source-bytes default-max-source-bytes}}]
   (let [max-bytes (validate-max-source-bytes! max-source-bytes)
         file (fs/as-path source)
         ^bytes raw (read-bounded-bytes file max-bytes)
         source-str (decode-utf8-strict raw file)
         digest (fs/sha256-hex raw)]
     {:file file :source-str source-str :digest digest})))

(defn- load-in-fresh-ns!
  [^String source-str ^String source-path ^String source-name digest accept]
  (let [space (create-ns (gensym "cordis.plugin.generation"))
        gen-ns (ns-name space)]
    (try
      (let [raw-desc (binding [*ns* space]
                       (refer 'clojure.core)
                       (with-open [reader (StringReader. source-str)]
                         (clojure.lang.Compiler/load reader source-path source-name)))
            desc (if (instance? clojure.lang.IObj raw-desc)
                   (vary-meta raw-desc assoc :cordis/gen-ns gen-ns)
                   raw-desc)]
        (accept {:descriptor desc
                 :gen-ns gen-ns
                 :digest digest}))
      (catch Throwable cause
        (when (identical? (find-ns gen-ns) space)
          (try (remove-ns gen-ns) (catch Throwable _ nil)))
        (throw cause)))))

(def ^:private aot-claimed-namespaces (atom #{}))

(defn- try-load-aot!
  [^String source-path digest accept]
  (when (and (string? digest) (= (count digest) 64) (re-matches #"[0-9a-f]{64}" digest))
    (let [class-base (str "cordis/aot/p" digest)
          loader (clojure.lang.RT/baseLoader)]
      (when (.getResource loader (str class-base "__init.class"))
        (let [ns-sym (symbol (str "cordis.aot.p" digest))
              claimed? (let [[prev _] (swap-vals! aot-claimed-namespaces conj ns-sym)]
                         (not (contains? prev ns-sym)))
              pre-ns (find-ns ns-sym)]
          (when (and claimed? (nil? pre-ns))
            (let [loaded-ns (volatile! nil)]
              (try
                (binding [*file* source-path]
                  (clojure.lang.RT/load class-base true))
                (let [space (find-ns ns-sym)
                      _ (vreset! loaded-ns space)
                      desc-var (some-> space (ns-resolve '__cordis_descriptor__))]
                  (when-not (var? desc-var)
                    (throw (ex-info "AOT plugin namespace missing __cordis_descriptor__" {:ns ns-sym})))
                  (let [raw-desc @desc-var
                        desc (if (instance? clojure.lang.IObj raw-desc)
                               (vary-meta raw-desc assoc :cordis/gen-ns ns-sym)
                               raw-desc)]
                    {:loaded? true
                     :result (accept {:descriptor desc
                                      :gen-ns ns-sym
                                      :digest digest})}))
                (catch Throwable cause
                  (when-let [cur (find-ns ns-sym)]
                    (when (and (nil? pre-ns)
                               (if-let [ln @loaded-ns] (identical? cur ln) true))
                      (try (remove-ns ns-sym) (catch Throwable _ nil))))
                  (throw cause))))))))))

(defn evaluate-checked
  "Single-read evaluation of a plugin file in an isolated anonymous generation
  namespace (or a SHA-256-matched precompiled AOT namespace when available on
  the classpath). Passes `{:descriptor :gen-ns :digest}` to `accept`."
  [source opts accept]
  (let [max-bytes (if (contains? opts :max-source-bytes)
                    (:max-source-bytes opts)
                    default-max-source-bytes)
        {:keys [^Path file source-str digest]} (read-source-file source {:max-source-bytes max-bytes})
        source-path (str file)]
    (if-let [aot (try-load-aot! source-path digest accept)]
      (:result aot)
      (load-in-fresh-ns! source-str source-path (str (.getFileName file)) digest accept))))

(defn evaluate-source-checked
  "Single-read evaluation of an in-memory Clojure source string in an isolated
  anonymous generation namespace."
  [source-str source-name opts accept]
  (when-not (string? source-str)
    (throw (ex-info "Expected Clojure plugin source as a string" {:source-name source-name})))
  (let [max-bytes (validate-max-source-bytes!
                    (if (contains? opts :max-source-bytes)
                      (:max-source-bytes opts)
                      default-max-source-bytes))
        label (or source-name "<memory>")
        too-large! #(throw (ex-info (str "Plugin source exceeds maximum size (" max-bytes " bytes): " label)
                                    {:reason :source-too-large
                                     :max-source-bytes max-bytes
                                     :source-name label}))]
    (when (> (.length ^String source-str) max-bytes) (too-large!))
    (let [^bytes raw (.getBytes ^String source-str StandardCharsets/UTF_8)]
      (when (> (alength raw) max-bytes) (too-large!))
      (load-in-fresh-ns! source-str label label (fs/sha256-hex raw) accept))))

(defn evaluate
  "Evaluate a plugin file in an isolated anonymous generation namespace."
  [source accept]
  (evaluate-checked source {} (fn [{:keys [descriptor]}] (accept descriptor))))

(defn evaluate-source
  "Evaluate an in-memory Clojure source string in an isolated anonymous generation namespace."
  [source-str source-name accept]
  (evaluate-source-checked source-str source-name {} (fn [{:keys [descriptor]}] (accept descriptor))))
