(require '[clojure.string :as str])
(import '[java.nio.charset StandardCharsets])

(def ^:private ascii-asset-name? #"^[A-Za-z0-9._-]+$")

(defn- valid-asset-name? [s]
  (and (string? s)
       (not= s ".")
       (not= s "..")
       (not (str/starts-with? s "."))
       (boolean (re-matches ascii-asset-name? s))))

(defn- valid-web-extension-entry? [k v]
  (and (keyword? k)
       (map? v)
       (valid-asset-name? (:id v))
       (string? (:root v))
       (not (str/blank? (:root v)))
       (not (str/includes? (:root v) "\u0000"))
       (or (nil? (:order v)) (integer? (:order v)))
       (or (nil? (:scripts v))
           (and (vector? (:scripts v))
                (every? #(and (valid-asset-name? %) (str/ends-with? % ".js")) (:scripts v))))
       (or (nil? (:styles v))
           (and (vector? (:styles v))
                (every? #(and (valid-asset-name? %) (str/ends-with? % ".css")) (:styles v))))))

(defn- freeze-web-extensions! [{:keys [entrypoint-value list-entrypoints attach! register-entrypoint] :as context}]
  (let [snapshot (into {} (entrypoint-value :web/extensions))
        ids (map (comp :id val) snapshot)]
    (when (not= (count ids) (count (distinct ids)))
      (throw (ex-info "Duplicate :web/extensions :id detected at startup" {:ids (vec ids)})))
    (let [already-frozen? (if list-entrypoints
                            (boolean (some #{:web/extensions-frozen} (list-entrypoints)))
                            (try (entrypoint-value :web/extensions-frozen) true
                                 (catch Exception _ false)))]
      (when-not already-frozen?
        (let [attach-fn (or attach! (get-in context [:host/admin :attach!]))]
          (cond
            attach-fn
            (attach-fn {:provides {:web/extensions-frozen snapshot}
                        :options {:web/extensions-frozen {:accepts? map? :unmodifiable true}}})
            register-entrypoint
            (register-entrypoint :web/extensions-frozen snapshot {:accepts? map? :unmodifiable true})))))
    snapshot))

(defn- plugin-lines [text]
  (into [] (comp (map str/trim) (remove #(or (str/blank? %) (str/starts-with? % "#"))))
        (str/split-lines (or text ""))))

(defn- plugins-from-fd [argument]
  (let [fd (when (string? argument) (parse-long argument))]
    (when-not (and fd (<= 0 fd Integer/MAX_VALUE))
      (throw (ex-info "Expected a nonnegative file descriptor for --plugins-fd" {:argument argument})))
    (plugin-lines
      (if (zero? fd)
        (String. (.readAllBytes System/in) StandardCharsets/UTF_8)
        (slurp (str "/dev/fd/" fd) :encoding "UTF-8")))))

(defn- plugins-from-file [path]
  (when (or (not (string? path)) (str/blank? path))
    (throw (ex-info "Expected a file path for --plugins-file" {:argument path})))
  (plugin-lines (slurp path :encoding "UTF-8")))

(defn- plugin-list [options]
  (loop [[option & more] options
         ids []
         fd nil
         file nil]
    (case option
      nil (cond
            (seq ids) ids
            fd (plugins-from-fd fd)
            file (plugins-from-file file)
            :else (plugin-lines (System/getenv "CORDIS_PLUGINS")))
      "--plugins-fd"
      (do
        (when (or fd file (empty? more))
          (throw (ex-info "Pass --plugins-fd FD once (and not together with --plugins-file)" {})))
        (recur (next more) ids (first more) file))
      "--plugins-file"
      (do
        (when (or file fd (empty? more))
          (throw (ex-info "Pass --plugins-file PATH once (and not together with --plugins-fd)" {})))
        (recur (next more) ids fd (first more)))
      (recur more (conj ids option) fd file))))

{:target :app/run
 :provides {:web/extensions {}}
 :options {:web/extensions {:ownership :disjoint
                            :entry-accepts? valid-web-extension-entry?}}
 :transform
 (fn [previous]
   (fn [{:keys [args register-plugin! entrypoint-value] :as context}]
     (if (:cordis.startup/registered? context)
       (previous context)
       (let [[options remaining] (split-with #(not= "--" %) args)
             context' (assoc context :cordis.startup/registered? true)]
         (doseq [id (plugin-list options)]
           (register-plugin! id))
         ;; Freeze startup-only :web/extensions BEFORE entering :app/run
         ;; so runtime plugin loads cannot inject additional web assets.
         ;; Restrict post-bootstrap :register-plugin! to the host's guarded wrapper.
         (let [frozen (freeze-web-extensions! context')
               runtime-register! (or (:cordis.main/guarded-register-plugin! context) register-plugin!)
               context'' (-> context'
                             (dissoc :cordis.main/guarded-register-plugin!)
                             (assoc :register-plugin! runtime-register!
                                    :web/extensions-frozen frozen))]
           ;; The new runner can wrap this one. Skip registration when it calls through,
           ;; including if a plugin reloaded cordis/plugins/startup.
           ((entrypoint-value :app/run) (assoc context'' :args (vec (next remaining)))))))))}
