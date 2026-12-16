(ns cordis.main
  (:require [clojure.string :as str]
            [cordis :as cordis]
            [cordis.registry :as registry]
            [cordis.workspace :as workspace])
  (:import [java.util.concurrent CountDownLatch TimeUnit]
           [java.util.concurrent.atomic AtomicBoolean]))

(def ^:private protected-runtime-plugins
  #{"cordis/plugins/llm/sandbox"
    "cordis/plugins/llm/tools"
    "cordis/plugins/llm/computer-use"})

(def ^:private protected-runtime-entrypoints
  #{:sandbox/policy
    :sandbox/spawn
    :sandbox/helpers
    :tools/run
    :chat/tools
    :computer-use/service})

(defn- guard-protected-plugin! [op id]
  (when (contains? protected-runtime-plugins id)
    (throw (ex-info (str "Plugin " id " is protected and cannot be modified via " (name op))
                    {:reason :forbidden :plugin-id id :op op}))))

(defn- merge-forbid-opt [opts k required-set]
  (cond
    (nil? opts) {k required-set}
    (map? opts)
    (let [existing (get opts k)]
      (when-not (or (nil? existing) (coll? existing))
        (throw (ex-info (str "Expected a collection for " k) {:reason :invalid-option k existing})))
      (assoc opts k (into required-set existing)))
    :else opts))

(defn- wrap-protected-op [op f opt-key required-set with-source?]
  (when f
    (if with-source?
      (fn
        ([id source-str]
         (guard-protected-plugin! op id)
         (f id source-str {opt-key required-set}))
        ([id source-str opts]
         (guard-protected-plugin! op id)
         (f id source-str (merge-forbid-opt opts opt-key required-set))))
      (fn
        ([id]
         (guard-protected-plugin! op id)
         (f id {opt-key required-set}))
        ([id opts]
         (guard-protected-plugin! op id)
         (f id (merge-forbid-opt opts opt-key required-set)))))))

(defn- guard-protected-attach! [plugin placement]
  (let [source-id (when (instance? clojure.lang.IMeta plugin)
                    (:cordis/source-id (meta plugin)))]
    (when (contains? protected-runtime-plugins source-id)
      (throw (ex-info (str "Plugin " source-id " is protected and cannot be modified via attach!")
                      {:reason :forbidden :plugin-id source-id :op :attach!})))
    (when (map? plugin)
      (let [targets (registry/plugin-target-keys plugin placement)]
        (when-let [bad (some protected-runtime-entrypoints targets)]
          (throw (ex-info (str "Entrypoint " bad " is protected and cannot be modified via attach!")
                          {:reason :forbidden :target bad :op :attach!})))))))

(defn- wrap-protected-attach [f]
  (when f
    (fn
      ([plugin]
       (guard-protected-attach! plugin {})
       (f plugin))
      ([plugin target]
       (guard-protected-attach! plugin {:override target})
       (f plugin target)))))

(defn parse-sandbox-policy
  "Parse CORDIS_SANDBOX_POLICY into :enforce | :disabled.
   Defaults to :enforce when unset/blank and fails closed (throws) on unrecognized values."
  [raw]
  (or (cond
        (or (nil? raw) (and (string? raw) (str/blank? raw))) :enforce
        (and (keyword? raw) (#{:enforce :disabled} raw)) raw
        (string? raw) (case (str/lower-case (str/trim raw))
                        "enforce" :enforce
                        "disabled" :disabled
                        nil))
      (throw (ex-info (str "Invalid CORDIS_SANDBOX_POLICY " (pr-str raw)
                           " (expected enforce or disabled)")
                      {:reason :invalid-sandbox-policy :value raw}))))

(defn host-config-from-env
  "Build immutable :host-config from environment variables (or an explicit env map).
  When `CORDIS_WORKSPACE`, `:workspace`, or `:resolve-workspace? true` is supplied,
  validates and provisions the concrete writable `:workspace/root`."
  ([] (host-config-from-env (into {} (System/getenv)) {}))
  ([env] (host-config-from-env env {}))
  ([env {:keys [workspace store-path resolve-workspace? protected-paths] :or {resolve-workspace? false}}]
   (let [env-ws (not-empty (some-> (get env "CORDIS_WORKSPACE") str str/trim))
         explicit-ws (not-empty (some-> workspace str str/trim))
         ws-raw (cond
                  explicit-ws explicit-ws
                  env-ws env-ws
                  resolve-workspace? (workspace/resolve-workspace-path env {:store-path store-path})
                  :else nil)
         ws-root (when ws-raw
                   (let [prot (or protected-paths
                                  (workspace/protected-paths-from-env env {:store-path store-path}))]
                     (workspace/ensure-workspace-root! ws-raw {:protected-paths prot})))]
     (cond-> {:sandbox/policy (parse-sandbox-policy (get env "CORDIS_SANDBOX_POLICY"))}
       ws-root (assoc :workspace/root ws-root)))))

(defn make-shutdown-coordinator
  "Create a two-latch shutdown coordinator (runner-done + close-done) for an application.
  Ensures server/runner teardown (draining HTTP, cancelling active runs) completes
  boundedly before idempotent (:close! app), without deadlocking System/exit."
  [app {:keys [shutdown-wait-ms] :or {shutdown-wait-ms 10000}}]
  (let [wait-ms (long (max 100 shutdown-wait-ms))
        runner-done (CountDownLatch. 1)
        close-done (CountDownLatch. 1)
        shutting-down? (AtomicBoolean. false)
        closed? (AtomicBoolean. false)
        callbacks (atom [])
        stop-lock (Object.)
        close-result (atom nil)
        run-stop-cb! (fn [cb]
                       (try
                         (cb)
                         (catch Throwable t
                           (binding [*out* *err*]
                             (println "Warning: shutdown stop callback threw:"
                                      (or (ex-message t) (.getSimpleName (class t))))))))
        invoke-stops! (fn []
                        (let [cbs (locking stop-lock
                                    (first (swap-vals! callbacks (constantly []))))]
                          (doseq [[_ cb] (rseq (vec cbs))]
                            (run-stop-cb! cb))))
        register-stop! (fn [cb]
                         (when-not (ifn? cb)
                           (throw (ex-info "Expected a zero-arg stop callback" {:callback cb})))
                         (let [token (Object.)
                               run-now? (locking stop-lock
                                          (if (.get shutting-down?)
                                            true
                                            (do (swap! callbacks conj [token cb])
                                                false)))]
                           (when run-now?
                             (run-stop-cb! cb))
                           (fn unregister! []
                             (locking stop-lock
                               (swap! callbacks (fn [xs] (filterv #(not (identical? token (first %))) xs))))
                             true)))
        close-once! (fn []
                      (if (.compareAndSet closed? false true)
                        (try
                          (let [summary (when-let [c! (:close! app)] (c!))]
                            (reset! close-result summary)
                            (when (and (map? summary)
                                       (some seq (vals (select-keys summary [:draining :quarantined :stopping-in-progress :faults]))))
                              (binding [*out* *err*]
                                (println "Warning: Cordis application close did not complete cleanly:"
                                         (pr-str (select-keys summary [:draining :quarantined :stopping-in-progress :faults])))))
                            summary)
                          (catch Throwable t
                            (binding [*out* *err*]
                              (println "Warning: Cordis application close threw:"
                                       (or (ex-message t) (.getSimpleName (class t)))))
                            nil)
                          (finally
                            (.countDown close-done)))
                        (let [interrupted? (volatile! false)]
                          (try (.await close-done wait-ms TimeUnit/MILLISECONDS)
                               (catch InterruptedException _ (vreset! interrupted? true)))
                          (when @interrupted?
                            (.interrupt (Thread/currentThread)))
                          @close-result)))
        mark-runner-done! (fn [] (.countDown runner-done))
        on-jvm-shutdown! (fn []
                           (let [interrupted? (volatile! false)]
                             (locking stop-lock
                               (.set shutting-down? true))
                             (invoke-stops!)
                             (try
                               (.await runner-done wait-ms TimeUnit/MILLISECONDS)
                               (catch InterruptedException _ (vreset! interrupted? true)))
                             (try
                               (close-once!)
                               (finally
                                 (when @interrupted?
                                   (.interrupt (Thread/currentThread)))))))]
    {:register-stop! register-stop!
     :mark-runner-done! mark-runner-done!
     :close-once! close-once!
     :on-jvm-shutdown! on-jvm-shutdown!
     :runner-done runner-done
     :close-done close-done
     :shutting-down? #(.get shutting-down?)}))

(def ^:private server-value-flags
  #{"--host" "--port" "--allowed-host" "--workspace"})

(def ^:private bootstrap-plugin-ids
  #{"cordis/plugins/llm/server-bootstrap" "llm/server-bootstrap"})

(def ^:private server-owner-plugin-ids
  #{"cordis/plugins/llm/server-owner" "llm/server-owner"})

(def ^:private server-owner-required-short-ids
  #{"settings" "llm/libraries" "llm/common" "llm/sqlite" "llm/events"
    "llm/threads" "llm/runs" "llm/attachments" "llm/server" "llm/http-server"})

(def ^:private server-runner-plugin-ids
  #{"cordis/plugins/llm/server-owner" "llm/server-owner"
    "cordis/plugins/llm/http-server" "llm/http-server"
    "cordis/plugins/llm/server" "llm/server"})

(defn- normalize-plugin-id [id]
  (when (string? id) (str/trim id)))

(defn- short-plugin-id [id]
  (let [s (normalize-plugin-id id)]
    (if (and s (str/starts-with? s "cordis/plugins/"))
      (subs s (count "cordis/plugins/"))
      s)))

(defn- strip-bootstrap-args
  "Mirror `llm/server-bootstrap/parse-bootstrap-args` verbatim: only consume
  `--rodeo` and `--manifest VAL` (forwarding `--` and `--manifest=...` intact)."
  [args]
  (loop [xs (seq args)
         forwarded []]
    (if-not xs
      forwarded
      (let [[arg & more] xs]
        (case arg
          "--rodeo" (recur more forwarded)
          "--manifest" (do
                         (when (or (empty? more) (not (string? (first more))) (str/blank? (first more)))
                           (throw (ex-info "Expected a manifest file path after --manifest"
                                           {:reason :invalid-args :argument "--manifest"})))
                         (recur (next more) forwarded))
          (recur more (conj forwarded arg)))))))

(defn- parse-plugin-lines [text]
  (into []
        (comp (map str/trim)
              (remove #(or (str/blank? %) (str/starts-with? % "#"))))
        (str/split-lines (or text ""))))

(defn- read-plugins-file-ids [path]
  (when (and (string? path) (not (str/blank? path)))
    (try
      (let [f (java.io.File. ^String path)]
        (when (.isFile f)
          (parse-plugin-lines (slurp f :encoding "UTF-8"))))
      (catch Exception _ nil))))

(defn- forwarded-server-args
  "Extract the actual argument vector forwarded to the LLM server runner for
  `startup-id`, matching `startup.clj` and `server-bootstrap.clj` precedence
  (including `--plugins-file` inspection and bootstrap-through-startup arg
  stripping), or `nil` when an unrelated runner is selected."
  [startup-id args]
  (let [sid (normalize-plugin-id startup-id)]
    (cond
      (contains? bootstrap-plugin-ids sid)
      (strip-bootstrap-args args)

      (or (= sid "cordis/plugins/startup") (= sid "startup"))
      (let [[options remaining] (split-with #(not= "--" %) args)
            [ids pfile pfd invalid?]
            (loop [[opt & more] options
                   acc []
                   pf nil
                   fd nil
                   bad? false]
              (case opt
                nil [acc pf fd bad?]
                "--plugins-fd"
                (if (or fd pf (empty? more))
                  (recur (next more) acc pf fd true)
                  (recur (next more) acc pf (first more) bad?))
                "--plugins-file"
                (if (or pf fd (empty? more))
                  (recur (next more) acc pf fd true)
                  (recur (next more) acc (first more) fd bad?))
                (recur more (conj acc (normalize-plugin-id opt)) pf fd bad?)))
            forwarded (next remaining)]
        ;; Mirror startup.clj/plugin-list precedence:
        ;; 1. Explicit IDs always win over --plugins-fd/--plugins-file/CORDIS_PLUGINS.
        ;; 2. --plugins-file inspects the actual listed plugins (never assuming a server).
        ;; 3. --plugins-fd cannot be pre-consumed before startup reads the pipe -> nil
        ;;    (default store remains protected and SQLite rechecks overlap at open).
        ;; 4. Otherwise inspect CORDIS_PLUGINS.
        (when (and (seq forwarded) (not invalid?))
          (let [selected-ids (cond
                               (seq ids) ids
                               pfd nil
                               pfile (read-plugins-file-ids pfile)
                               :else (parse-plugin-lines (System/getenv "CORDIS_PLUGINS")))
                short-set (into #{} (keep short-plugin-id) selected-ids)
                ;; `server-owner` only activates (and overrides `:app/run`) when its
                ;; required provider plugins are present; when dormant after bootstrap,
                ;; `server-bootstrap` remains the effective `:app/run` owner.
                owner-activatable? (every? #(contains? short-set %) server-owner-required-short-ids)
                last-runner (reduce (fn [acc id]
                                      (cond
                                        (contains? bootstrap-plugin-ids id) :bootstrap
                                        (contains? server-owner-plugin-ids id) (if owner-activatable? :server (or acc :server))
                                        (contains? server-runner-plugin-ids id) (or acc :server)
                                        :else acc))
                                    nil
                                    selected-ids)]
            (case last-runner
              :bootstrap (strip-bootstrap-args forwarded)
              :server (vec forwarded)
              nil))))

      (contains? server-runner-plugin-ids sid)
      (vec args)

      :else nil)))

(defn- parse-store-path-from-server-args
  "Grammar-aware parser matching `llm/server-owner/parse-cli-args`: skips values
  owned by other value-taking flags, rejects missing/blank `--store-path` values,
  and preserves raw non-blank path text without trimming."
  [server-args]
  (loop [xs (seq server-args)
         found nil]
    (if-not xs
      found
      (let [[a & more] xs]
        (cond
          (= "--store-path" a)
          (let [v (first more)]
            (when (or (empty? more) (not (string? v)) (str/blank? v))
              (throw (ex-info "--store-path requires a non-blank file path"
                              {:reason :invalid-args :argument "--store-path"})))
            (recur (next more) v))

          (and (string? a) (str/starts-with? a "--store-path="))
          (let [v (subs a (count "--store-path="))]
            (when (str/blank? v)
              (throw (ex-info "--store-path requires a non-blank file path"
                              {:reason :invalid-args :argument a})))
            (recur more v))

          (contains? server-value-flags a)
          (recur (next more) found)

          :else
          (recur more found))))))

(defn- extract-store-path-arg
  "Extract the validated `--store-path` value from the forwarded server argument
  vector. 2-arity scopes extraction to known server/startup entrypoints so
  unrelated runners cannot override workspace protection defaults."
  ([args]
   (let [[_ remaining] (split-with #(not= "--" %) args)
         server-args (if (seq remaining) (next remaining) args)]
     (parse-store-path-from-server-args server-args)))
  ([startup-id args]
   (when-let [server-args (forwarded-server-args startup-id args)]
     (parse-store-path-from-server-args server-args))))

(defn run
  "Register :app/run (and host-owned :workspace/root when configured) in app,
  attach the startup plugin, and call the resulting runner.
  3-arity preserves caller ownership of `app`. Pass `{:close-on-exit? true}` (used by `-main`)
  to coordinate JVM shutdown and close `app` in `finally`."
  ([app startup-id args]
   (run app startup-id args {}))
  ([app startup-id args {:keys [close-on-exit? register-shutdown-hook? shutdown-wait-ms coordinator workspace-root]
                         :or {close-on-exit? false
                              register-shutdown-hook? false
                              shutdown-wait-ms 10000}}]
   (let [{:keys [register-entrypoint register-plugin! reload-plugin!
                 define-plugin! reload-plugin-source! detach-plugin! detach-plugin-with-report!
                 attach!
                 entrypoint-value list-entrypoints list-fibers list-plugins]} app
         {:keys [workspace] filtered-args :args}
         (workspace/extract-workspace-arg args {:stop-at-double-dash? true})
         eff-ws-root (or workspace-root
                         (when workspace
                           (workspace/ensure-workspace-root!
                             workspace
                             {:protected-paths (workspace/protected-paths-from-env
                                                 (into {} (System/getenv))
                                                 {:store-path (extract-store-path-arg startup-id filtered-args)})})))
         guarded-reload! (wrap-protected-op :reload-plugin! reload-plugin! :forbid-targets protected-runtime-entrypoints false)
         guarded-register! (wrap-protected-op :register-plugin! register-plugin! :forbid-targets protected-runtime-entrypoints false)
         admin (cond-> {:define-plugin! (wrap-protected-op :define-plugin! define-plugin! :forbid-targets protected-runtime-entrypoints true)
                        :reload-plugin-source! (wrap-protected-op :reload-plugin-source! reload-plugin-source! :forbid-targets protected-runtime-entrypoints true)
                        :detach-plugin! (wrap-protected-op :detach-plugin! detach-plugin! :forbid-retire-plugins protected-runtime-plugins false)
                        :attach! (wrap-protected-attach attach!)}
                 detach-plugin-with-report!
                 (assoc :detach-plugin-with-report!
                        (wrap-protected-op :detach-plugin-with-report! detach-plugin-with-report! :forbid-retire-plugins protected-runtime-plugins false)))
         coord (or coordinator (make-shutdown-coordinator app {:shutdown-wait-ms shutdown-wait-ms}))
         hook (when register-shutdown-hook?
                (Thread. ^Runnable (:on-jvm-shutdown! coord) "Cordis main shutdown"))
         hook-registered? (atom false)]
     (try
       (when hook
         (.addShutdownHook (Runtime/getRuntime) hook)
         (reset! hook-registered? true))
       (register-entrypoint :app/run (constantly 0) {:accepts? ifn?})
       (when eff-ws-root
         (register-entrypoint :workspace/root eff-ws-root {:accepts? string? :unmodifiable true})
         (register-entrypoint :workspace/config
                              {:root eff-ws-root :writable? true :effect-class :workspace-direct}
                              {:accepts? map? :unmodifiable true}))
       (register-plugin! startup-id)
       (let [runner (entrypoint-value :app/run)]
         (runner (cond-> {:args filtered-args
                          :startup-id startup-id
                          :entrypoint-value entrypoint-value
                          :list-entrypoints list-entrypoints
                          :list-fibers list-fibers
                          :list-plugins list-plugins
                          :register-plugin! register-plugin!
                          :cordis.main/guarded-register-plugin! guarded-register!
                          :reload-plugin! guarded-reload!
                          :host/admin admin
                          :shutdown/register-stop! (:register-stop! coord)}
                   eff-ws-root (assoc :workspace/root eff-ws-root))))
       (finally
         ((:mark-runner-done! coord))
         (when @hook-registered?
           (try (.removeShutdownHook (Runtime/getRuntime) hook)
                (catch IllegalStateException _)))
         (when close-on-exit?
           ((:close-once! coord))))))))

(defn -main [& [startup-id & args]]
  (if startup-id
    (let [{:keys [workspace] remaining-args :args} (workspace/extract-workspace-arg args {:stop-at-double-dash? true})
          store-arg (extract-store-path-arg startup-id remaining-args)
          host-config (host-config-from-env (into {} (System/getenv))
                                            {:workspace workspace
                                             :store-path store-arg
                                             :resolve-workspace? true})
          app (cordis/application {:host-config host-config})
          status (run app startup-id remaining-args {:close-on-exit? true
                                                     :register-shutdown-hook? true
                                                     :workspace-root (:workspace/root host-config)})]
      (when-not (and (integer? status) (<= Integer/MIN_VALUE status Integer/MAX_VALUE))
        (throw (ex-info "The :app/run entrypoint must return an integer exit status in the JVM int range"
                        {:status status})))
      (System/exit (int status)))
    (do
      (binding [*out* *err*]
        (println "Usage: clojure -M -m cordis.main STARTUP-PLUGIN-ID [--workspace DIR] [ARG ...]"))
      (System/exit 2))))
