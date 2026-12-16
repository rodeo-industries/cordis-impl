(ns ^:no-doc cordis.aot-compile
  "Build-time AOT compiler for Cordis plugin manifests.
  Each plugin file is compiled into a SHA-256-keyed namespace `cordis.aot.p<sha256-hex64>`
  so runtime loading in `cordis.plugin-files/evaluate-checked` skips Clojure
  parsing, macroexpansion, and bytecode emission while staying cryptographically
  pinned to the exact plugin source bytes on disk."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [cordis]
            [cordis.plugin-files :as pf])
  (:import [clojure.lang Compiler]
           [java.io StringReader]))

(defn- parse-manifest-file [path]
  (->> (str/split-lines (slurp path :encoding "UTF-8"))
       (map str/trim)
       (remove #(or (str/blank? %) (str/starts-with? % "#")))
       vec))

(def ^:private default-bootstrap-plugins
  ["llm/server-bootstrap" "startup" "llm/http-server" "llm/server-owner"])

(defn- manifest-plugins [manifest-path]
  (->> (concat (parse-manifest-file manifest-path)
               default-bootstrap-plugins)
       distinct
       vec))

(defn- full-plugin-id [plugin-id]
  (if (str/starts-with? plugin-id "cordis/plugins/")
    plugin-id
    (str "cordis/plugins/" plugin-id)))

(defn- token-delim? [^long code]
  (or (Character/isWhitespace (int code))
      (case (int code)
        (34 40 41 44 59 64 91 92 93 94 96 123 125 126) true
        false)))

(defn- macro-char? [^long code]
  (or (token-delim? code)
      (case (int code)
        (35 37 39) true ; # % '
        false)))

(defn- digit-char? [^long code]
  (and (>= code 48) (<= code 57)))

(defn- number-start? [^String s ^long i ^long n]
  (let [c (int (.charAt s i))]
    (or (digit-char? c)
        (and (or (== c 43) (== c 45)) ; + -
             (< (inc i) n)
             (digit-char? (int (.charAt s (inc i))))))))

(defn- scan-number ^long [^String s ^long start ^long n]
  (loop [i start]
    (if (or (>= i n) (macro-char? (int (.charAt s i)))) i (recur (inc i)))))

(declare scan-form)

(defn- skip-line-comment ^long [^String s ^long start ^long n]
  (loop [i start]
    (if (>= i n)
      n
      (let [c (.charAt s i)]
        (if (or (= c \newline) (= c \return))
          (inc i)
          (recur (inc i)))))))

(defn- skip-ws-and-discards ^long [^String s ^long idx ^long n]
  (loop [i idx]
    (if (>= i n)
      i
      (let [c (.charAt s i)]
        (cond
          (or (Character/isWhitespace c) (= c \,)) (recur (inc i))
          (= c \;) (recur (skip-line-comment s (inc i) n))
          (and (= c \#) (< (inc i) n) (= \! (.charAt s (inc i))))
          (recur (skip-line-comment s (+ i 2) n))
          (and (= c \#) (< (inc i) n) (= \_ (.charAt s (inc i))))
          (recur (long (scan-form s (+ i 2) n)))
          :else i)))))

(defn- scan-string ^long [^String s ^long start ^long n]
  (loop [i (inc start)]
    (when (>= i n)
      (throw (ex-info "Unterminated string or regex literal in plugin source" {:offset start})))
    (let [c (.charAt s i)]
      (cond (= c \\) (recur (+ i 2))
            (= c \") (inc i)
            :else (recur (inc i))))))

(defn- scan-token ^long [^String s ^long start ^long n]
  (loop [i start]
    (if (or (>= i n) (token-delim? (int (.charAt s i)))) i (recur (inc i)))))

(defn- scan-form ^long [^String s ^long start ^long n]
  (let [i (skip-ws-and-discards s start n)]
    (when (>= i n)
      (throw (ex-info "Unexpected EOF while scanning plugin form" {:offset i})))
    (let [c (.charAt s i)
          end
          (long
            (case c
              \" (scan-string s i n)
              \\ (if (>= (inc i) n)
                   (throw (ex-info "Unterminated character literal in plugin source" {:offset i}))
                   (scan-token s (+ i 2) n))
              (\) \] \})
              (throw (ex-info (str "Unmatched delimiter " c " in plugin source")
                              {:delimiter c :offset i}))
              (\( \[ \{)
              (let [close (case c \( \) \[ \] \{ \})]
                (loop [p (skip-ws-and-discards s (inc i) n)]
                  (cond
                    (>= p n) (throw (ex-info "Unbalanced delimiter in plugin source" {:open c :offset i}))
                    (= close (.charAt s p)) (inc p)
                    :else (let [next-p (scan-form s p n)]
                            (when (<= next-p p)
                              (throw (ex-info "Scanner failed to advance inside collection" {:offset p})))
                            (recur (skip-ws-and-discards s next-p n))))))
              (\' \` \@) (scan-form s (inc i) n)
              \~ (scan-form s (if (and (< (inc i) n) (= \@ (.charAt s (inc i)))) (+ i 2) (inc i)) n)
              \^ (scan-form s (scan-form s (inc i) n) n)
              \# (let [j (inc i)]
                   (when (>= j n)
                     (throw (ex-info "Unexpected EOF after # dispatch in plugin source" {:offset i})))
                   (case (.charAt s j)
                     \" (scan-string s j n)
                     (\{ \() (scan-form s j n)
                     \' (scan-form s (inc j) n)
                     \^ (scan-form s (scan-form s (inc j) n) n)
                     \? (scan-form s (if (and (< (inc j) n) (= \@ (.charAt s (inc j)))) (+ j 2) (inc j)) n)
                     \# (let [sym-end (scan-token s (inc j) n)]
                          (when (<= sym-end (inc j))
                            (throw (ex-info "Expected symbolic value after ## in plugin source" {:offset i})))
                          sym-end)
                     \: (let [k (if (and (< (inc j) n) (= \: (.charAt s (inc j)))) (+ j 2) (inc j))
                              after-ns (if (and (< k n) (= \{ (.charAt s k))) k (scan-token s k n))]
                          (scan-form s after-ns n))
                     (let [tag-end (scan-token s j n)]
                       (when (<= tag-end j)
                         (throw (ex-info "Invalid # dispatch in plugin source" {:offset i})) )
                       (scan-form s tag-end n))))
              (if (number-start? s i n)
                (scan-number s i n)
                (scan-token s i n))))]
      (when (<= end i)
        (throw (ex-info "Scanner failed to advance while reading plugin form" {:offset i :char c})))
      end)))

(defn- split-last-form
  "Locate the last non-discarded top-level form in `source-str` using an
  offset-preserving lexical scanner (without evaluating forms or resolving
  namespace aliases). Returns `[prefix last-form trailing]`."
  [^String source-str]
  (let [n (.length source-str)]
    (loop [i (skip-ws-and-discards source-str 0 n)
           last-span nil]
      (if (>= i n)
        (if-let [[s e] last-span]
          [(subs source-str 0 s) (subs source-str s e) (subs source-str e)]
          (throw (ex-info "Plugin file contains no top-level forms" {})))
        (let [end (scan-form source-str i n)]
          (when (<= end i)
            (throw (ex-info "Scanner failed to advance at top level" {:offset i})))
          (recur (skip-ws-and-discards source-str end n) [i end]))))))

(def ^:dynamic ^:private *aot-compile-file* nil)

(defn ^:no-doc enter-compile-file!
  "Update Compiler/compile's own dynamic `*file*` frame to the original plugin
  source path so subsequent top-level forms see the real path during AOT
  compilation (and Compiler/compile's finally restores the caller's frame)."
  []
  (when-let [f *aot-compile-file*]
    (set! *file* f)))

(defn- compile-plugin! [plugin-root compile-path plugin-id]
  (let [file (pf/resolve-file [plugin-root] (full-plugin-id plugin-id))
        {:keys [source-str digest]} (pf/read-source-file file)
        ns-name-str (str "cordis.aot.p" digest)
        [prefix last-form trailing] (split-last-form source-str)
        wrapped (str "(ns " ns-name-str ")\n"
                     "(when-let [f (some-> (find-ns 'cordis.aot-compile) (ns-resolve 'enter-compile-file!))] (f))\n"
                     prefix "\n"
                     "(def ^:cordis/descriptor __cordis_descriptor__\n"
                     last-form "\n)\n"
                     trailing)]
    (binding [*aot-compile-file* (str file)
              *compile-path* compile-path
              *compile-files* true]
      (cordis/with-aot-evaluation-scope
        (fn []
          (with-open [rdr (StringReader. wrapped)]
            (Compiler/compile rdr (str "cordis/aot/p" digest ".clj") (str "p" digest ".clj"))))))
    ns-name-str))

(defn- train-cds! [manifest-path plugin-root]
  (require 'cordis.main 'clojure.data.json 'clojure.java.io 'clojure.edn)
  (Class/forName "org.sqlite.JDBC")
  (let [plugins (manifest-plugins manifest-path)
        loaded (atom 0)
        failed (atom [])]
    (doseq [p plugins]
      (let [file (pf/resolve-file [plugin-root] (full-plugin-id p))
            {:keys [digest]} (pf/read-source-file file)
            class-base (str "cordis/aot/p" digest)]
        (when (.getResource (clojure.lang.RT/baseLoader) (str class-base "__init.class"))
          (try
            (binding [*file* (str file)]
              (cordis/with-aot-evaluation-scope
                #(clojure.lang.RT/load class-base true)))
            (swap! loaded inc)
            (catch Throwable t
              (swap! failed conj [p (or (.getMessage t) (.getName (class t)))]))))))
    (println (format "[cds] Trained AppCDS across %d / %d AOT plugin namespaces"
                     @loaded (count plugins)))
    (when (seq @failed)
      (println "[cds] Skipped during training:")
      (doseq [[p msg] @failed]
        (println (format "  - %s: %s" p msg))))))

(defn -main [& args]
  (if (= "--train-cds" (first args))
    (let [[_ manifest-path plugin-root] args]
      (when-not (and manifest-path plugin-root)
        (throw (ex-info "Usage: cordis.aot-compile --train-cds <manifest> <plugin-root>" {:args args})))
      (train-cds! manifest-path plugin-root))
    (let [[manifest-path plugin-root compile-path] args]
      (when-not (and manifest-path plugin-root compile-path)
        (throw (ex-info "Usage: cordis.aot-compile <manifest> <plugin-root> <compile-path>" {:args args})))
      (.mkdirs (io/file compile-path))
      ;; 1. Compile all core namespaces explicitly (some are already in *loaded-libs*)
      (binding [*compile-path* compile-path]
        (doseq [ns-sym '[cordis.core
                         cordis.windows-acl
                         cordis.fs
                         cordis.resources
                         cordis.registry
                         cordis.plugin-files
                         cordis.workspace
                         cordis
                         cordis.main
                         cordis.aot-compile
                         clojure.data.json]]
          (compile ns-sym)))
      ;; 2. Compile every plugin in manifest + bootstrap/server plugins
      (let [plugins (manifest-plugins manifest-path)
            compiled (atom [])
            failed (atom [])]
        (doseq [p plugins]
          (try
            (let [ns-str (compile-plugin! plugin-root compile-path p)]
              (swap! compiled conj ns-str))
            (catch Throwable t
              (swap! failed conj [p (or (.getMessage t) (.getName (class t)))]))))
        (println (format "[aot] Compiled %d / %d plugins into %s"
                         (count @compiled) (count plugins) compile-path))
        (when (seq @failed)
          (println "[aot] Skipped plugins (will use dynamic load fallback):")
          (doseq [[p msg] @failed]
            (println (format "  - %s: %s" p msg))))
        ;; Write manifest of compiled AOT namespace names for inspection
        (spit (io/file compile-path "aot-namespaces.txt")
              (str/join "\n" @compiled))))))
