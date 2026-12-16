(require '[clojure.edn :as edn]
         '[clojure.java.io :as io]
         '[clojure.pprint :as pprint]
         '[cordis.fs :as fs])
(import '[java.io PushbackReader]
        '[java.nio.charset StandardCharsets]
        '[java.nio.file Files NoSuchFileException Path])

(defn- resolve-settings-path
  ([] (resolve-settings-path {:os-name (System/getProperty "os.name")
                              :settings-file (System/getenv "CORDIS_SETTINGS_FILE")
                              :xdg-config-home (System/getenv "XDG_CONFIG_HOME")
                              :appdata (System/getenv "APPDATA")
                              :local-appdata (System/getenv "LOCALAPPDATA")
                              :user-home (System/getProperty "user.home")}))
  ([{:keys [os-name settings-file xdg-config-home appdata local-appdata user-home]}]
   (let [^java.io.File target
         (if (not-empty settings-file)
           (io/file settings-file)
           (let [parts (fs/default-config-dir-parts
                         {:os-name os-name
                          :xdg-config-home xdg-config-home
                          :appdata appdata
                          :local-appdata local-appdata
                          :user-home user-home})]
             (apply io/file (conj (vec parts) "settings.edn"))))]
     (.toPath (.getCanonicalFile target)))))

(def ^:private settings-path (resolve-settings-path))

(defn- read-overrides [^Path path]
  (try
    (fs/retry-transient-io
      5
      (fn []
        (try
          (with-open [in (PushbackReader. (Files/newBufferedReader path StandardCharsets/UTF_8))]
            (let [end (Object.)
                  opts {:eof end}
                  value (edn/read opts in)]
              (when-not (and (map? value) (identical? end (edn/read opts in)))
                (throw (ex-info "Expected one EDN map" {})))
              value))
          (catch NoSuchFileException _ {}))))
    (catch Exception e
      (throw (ex-info (str "Could not read " path ". " (ex-message e)) {} e)))))

(defn- overlay [base override]
  (if (and (map? base) (map? override))
    (merge-with overlay base override)
    override))

(defn- settings [{:keys [entrypoint-value] :as context}]
  (let [store (or (:threads/path context) (not-empty (System/getenv "CORDIS_SERVER_STORE_PATH")))
        overrides (locking (fs/path-lock-stripe (fs/lock-sibling-path settings-path))
                    (read-overrides settings-path))]
    (cond-> (overlay (entrypoint-value :settings/defaults) overrides)
      store (assoc :threads/path store))))

(defn- save! [^Path path values]
  (let [text (binding [*print-readably* true *print-namespace-maps* false *print-length* nil *print-level* nil]
               (with-out-str (pprint/pprint values)))]
    (when-not (= values (edn/read-string text))
      (throw (ex-info "Settings must round-trip as EDN" {})))
    (fs/atomic-write-private! path (.getBytes ^String text StandardCharsets/UTF_8) ".settings-" ".edn")))

(defn- set-setting! [path value]
  (when-not (and (vector? path) (seq path))
    (throw (ex-info "Expected a nonempty settings key path" {:path path})))
  (let [^Path file settings-path]
    (fs/with-locked-file file
      #(save! file (assoc-in (read-overrides file) path value)))
    value))

{:provides {:settings/defaults {}
            :settings/get settings
            :settings/set! set-setting!}
 :options {:settings/defaults {:accepts? map?}
           :settings/get {:accepts? ifn?}
           :settings/set! {:accepts? ifn?}}}
