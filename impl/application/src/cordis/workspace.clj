(ns cordis.workspace
  "Host-owned concrete workspace validation, provisioning, and cross-platform
  human-readable relative path resolution (macOS & Windows parity, zero external deps)."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [cordis.fs :as fs])
  (:import [java.io File IOException]
           [java.nio.charset StandardCharsets]
           [java.nio.file FileAlreadyExistsException Files LinkOption NoSuchFileException Path]
           [java.nio.file.attribute AclEntry AclEntryFlag AclEntryPermission AclEntryType
                                    AclFileAttributeView BasicFileAttributes FileAttribute PosixFilePermissions]
           [java.util EnumSet Locale UUID]))

(def ^:private ^"[Ljava.nio.file.LinkOption;" no-links
  (into-array LinkOption [LinkOption/NOFOLLOW_LINKS]))

(def ^:private ^"[Ljava.nio.file.LinkOption;" follow-links
  (make-array LinkOption 0))

(def ^:private appcontainer-pkg-sid-pattern
  #"(?i)(?:.*\\)?S-1-15-2-(?:(?:[0-9]+-){6}|(?:[0-9]+-){10})[0-9]+")

(def ^:private all-app-packages-pattern
  #"(?i)(?:.*\\)?(?:S-1-15-2-1|ALL APPLICATION PACKAGES)")

(def ^:private posix-system-roots
  #{"/" "/bin" "/sbin" "/usr" "/usr/bin" "/usr/sbin"
    "/usr/local" "/usr/local/bin" "/opt" "/opt/homebrew" "/opt/homebrew/bin"
    "/System" "/Library" "/private" "/private/tmp" "/private/var" "/private/var/tmp"
    "/var" "/var/tmp" "/tmp" "/Users" "/home" "/Applications"
    "/etc" "/private/etc" "/dev" "/Volumes"})

(def ^:private posix-system-roots-lower
  (into #{} (map (fn [^String s] (.toLowerCase s Locale/ROOT))) posix-system-roots))

(def ^:private windows-dynamic-env-vars
  ["USERPROFILE" "LOCALAPPDATA" "APPDATA" "TEMP" "TMP"
   "PROGRAMDATA" "PROGRAMFILES" "PROGRAMFILES(X86)" "SYSTEMROOT" "WINDIR"])

(def ^:private windows-reserved-names
  #{"con" "prn" "aux" "nul"
    "com1" "com2" "com3" "com4" "com5" "com6" "com7" "com8" "com9"
    "lpt1" "lpt2" "lpt3" "lpt4" "lpt5" "lpt6" "lpt7" "lpt8" "lpt9"})

(def ^:private reserved-internal-prefixes
  [".cordis" ".edit" ".search-index" ".tmp-"])

(def ^:private max-segment-utf8-bytes 255)
(def ^:private max-rel-path-utf8-bytes 200)

(defn windows-os?
  ([] (fs/windows-os?))
  ([os-name] (fs/windows-os? os-name)))

(defn platform
  ([] (platform (System/getProperty "os.name")))
  ([os-name]
   (let [^String raw (or os-name "")
         os (.toLowerCase raw Locale/ROOT)]
     (cond
       (or (= os "mac os x")
           (str/starts-with? os "mac")
           (str/includes? os "darwin")) :macos
       (str/starts-with? os "windows") :windows
       :else :other))))

(defn- strip-trailing-slashes ^String [^String s]
  (if (or (str/blank? s) (= "/" s))
    s
    (let [trimmed (str/replace s #"/+$" "")]
      (if (empty? trimmed) "/" trimmed))))

(defn windows-style-path? [^String s]
  (boolean (and (string? s)
                (or (re-find #"^[A-Za-z]:" s)
                    (str/starts-with? s "\\\\")
                    (str/starts-with? s "//?/")
                    (str/starts-with? s "//./")))))

(defn- collapse-path-segments [segments]
  (reduce (fn [acc seg]
            (cond
              (or (empty? seg) (= "." seg)) acc
              (= ".." seg) (if (seq acc) (pop acc) acc)
              :else (conj acc seg)))
          []
          segments))

(defn normalize-windows-path ^String [^String s]
  (let [fwd (str/replace s "\\" "/")
        lower (.toLowerCase ^String fwd Locale/ROOT)
        stripped (cond
                   (str/starts-with? lower "//?/unc/") (str "//" (subs lower 8))
                   (str/starts-with? lower "//./unc/") (str "//" (subs lower 8))
                   (str/starts-with? lower "//?/") (subs lower 4)
                   (str/starts-with? lower "//./") (subs lower 4)
                   :else lower)
        unc? (str/starts-with? stripped "//")
        drive-match (when-not unc? (re-find #"^([a-z]:)(?:/(.*))?$" stripped))]
    (cond
      drive-match
      (let [drive (nth drive-match 1)
            rest-str (or (nth drive-match 2) "")
            segs (collapse-path-segments (str/split rest-str #"/"))]
        (if (seq segs)
          (str drive "/" (str/join "/" segs))
          drive))

      unc?
      (let [parts (remove empty? (str/split (subs stripped 2) #"/"))
            server (first parts)
            share (second parts)
            segs (collapse-path-segments (drop 2 parts))]
        (if (and server share)
          (if (seq segs)
            (str "//" server "/" share "/" (str/join "/" segs))
            (str "//" server "/" share))
          (strip-trailing-slashes stripped)))

      :else
      (strip-trailing-slashes stripped))))

(defn- path->str [p]
  (cond
    (string? p) p
    (instance? File p) (.getPath ^File p)
    (instance? Path p) (str p)
    :else nil))

(defn canonicalize-path
  "Resolve existing path via toRealPath, or resolve the deepest existing ancestor
  plus normalized remaining segments when the target does not yet exist."
  ^String [p]
  (str (fs/resolve-with-real-ancestor (fs/as-path p))))

(defn- dynamic-posix-system-roots []
  (let [home (not-empty (System/getProperty "user.home"))
        tmpdir (not-empty (System/getProperty "java.io.tmpdir"))
        env-tmpdir (not-empty (System/getenv "TMPDIR"))
        raw-candidates (keep identity
                             [home
                              (when home (str (strip-trailing-slashes home) "/.local"))
                              (when home (str (strip-trailing-slashes home) "/.local/bin"))
                              tmpdir
                              env-tmpdir])]
    (reduce (fn [acc ^String raw]
              (if (windows-style-path? raw)
                acc
                (let [trimmed (strip-trailing-slashes raw)
                      canon (try (strip-trailing-slashes (canonicalize-path raw))
                                 (catch Exception _ nil))]
                  (cond-> (conj acc trimmed)
                    canon (conj canon)))))
            #{}
            raw-candidates)))

(defn- collect-win-paths [raws win?]
  (reduce (fn [acc ^String raw]
            (if-not (windows-style-path? raw)
              acc
              (let [norm (normalize-windows-path raw)
                    canon (when win?
                            (try (normalize-windows-path (canonicalize-path raw))
                                 (catch Exception _ nil)))]
                (cond-> (conj acc norm)
                  canon (conj canon)))))
          #{}
          raws))

(defn- dynamic-windows-system-roots []
  (let [env-vals (keep #(not-empty (System/getenv ^String %)) windows-dynamic-env-vars)
        home (not-empty (System/getProperty "user.home"))
        tmpdir (not-empty (System/getProperty "java.io.tmpdir"))
        user-profile (or (not-empty (System/getenv "USERPROFILE"))
                         (when (and home (windows-style-path? home)) home))
        extra-raw (keep identity
                        (concat
                          env-vals
                          (when (and home (windows-style-path? home)) [home])
                          (when (and tmpdir (windows-style-path? tmpdir)) [tmpdir])
                          (when user-profile
                            [(str user-profile "\\AppData")
                             (str user-profile "\\AppData\\Local")
                             (str user-profile "\\AppData\\Roaming")
                             (str user-profile "\\.local")
                             (str user-profile "\\.local\\bin")])))
        win? (= :windows (platform))]
    {:exact (collect-win-paths extra-raw win?)
     :win-roots (collect-win-paths (keep #(not-empty (System/getenv ^String %)) ["SYSTEMROOT" "WINDIR"]) win?)}))

(defn- windows-system-root? [^String norm-lower {:keys [exact win-roots]}]
  (boolean
    (or (re-matches #"^[a-z]:$" norm-lower)
        (re-matches #"^//[^/]+/[^/]+$" norm-lower)
        (re-matches #"^[a-z]:/windows(/.*)?$" norm-lower)
        (re-matches #"^[a-z]:/program files( \(x86\))?(/common files)?$" norm-lower)
        (re-matches #"^[a-z]:/(programdata|users|users/public|users/default|temp|tmp)$" norm-lower)
        (contains? exact norm-lower)
        (some (fn [^String wr]
                (or (= norm-lower wr)
                    (str/starts-with? norm-lower (str wr "/"))))
              win-roots))))

(defn- posix-system-root? [^String p dynamic-roots case-insensitive?]
  (let [trimmed (strip-trailing-slashes p)]
    (if case-insensitive?
      (let [lower (.toLowerCase trimmed Locale/ROOT)]
        (or (contains? posix-system-roots-lower lower)
            (boolean (some (fn [^String r] (= lower (.toLowerCase r Locale/ROOT))) dynamic-roots))))
      (or (contains? posix-system-roots trimmed)
          (contains? dynamic-roots trimmed)))))

(defn- system-dir-with-roots? [dir dyn-win-delay dyn-posix-delay]
  (if (nil? dir)
    false
    (let [raw-str (path->str dir)]
      (cond
        (or (nil? raw-str) (str/blank? raw-str)) false
        (str/includes? ^String raw-str "\u0000") true
        :else
        (let [plat (platform)
              win? (= :windows plat)
              case-insensitive? (or win? (= :macos plat))]
          (if (windows-style-path? raw-str)
            (let [dyn @dyn-win-delay
                  raw-norm (normalize-windows-path raw-str)
                  canon-norm (when win?
                               (try (normalize-windows-path (canonicalize-path dir))
                                    (catch Exception _ nil)))
                  nil-parent? (when win?
                                (try
                                  (let [^Path p (.normalize (.toAbsolutePath (fs/as-path dir)))]
                                    (nil? (.getParent p)))
                                  (catch Exception _ false)))]
              (boolean
                (or nil-parent?
                    (windows-system-root? raw-norm dyn)
                    (and canon-norm (windows-system-root? canon-norm dyn)))))
            (let [dyn @dyn-posix-delay
                  raw-trimmed (strip-trailing-slashes raw-str)
                  raw-norm (try
                             (let [^Path p (fs/as-path dir)]
                               (if (.isAbsolute p)
                                 (strip-trailing-slashes (str (.normalize p)))
                                 raw-trimmed))
                             (catch Exception _ raw-trimmed))
                  canon (try (strip-trailing-slashes (canonicalize-path dir))
                             (catch Exception _ nil))
                  nil-parent? (try
                                (let [^Path p (fs/as-path dir)]
                                  (or (and (.isAbsolute p) (nil? (.getParent (.normalize p))))
                                      (and canon (nil? (.getParent (fs/as-path canon))))))
                                (catch Exception _ false))]
              (boolean
                (or nil-parent?
                    (posix-system-root? raw-trimmed dyn case-insensitive?)
                    (posix-system-root? raw-norm dyn case-insensitive?)
                    (and canon (posix-system-root? canon dyn case-insensitive?)))))))))))

(defn system-dir?
  "Return true if `dir` is a filesystem root, OS system directory, user home,
  temp root, or shared user root (checked on macOS/POSIX and Windows paths)."
  [dir]
  (system-dir-with-roots? dir
                          (delay (dynamic-windows-system-roots))
                          (delay (dynamic-posix-system-roots))))

;; ---- Owner-only permissions (POSIX 0700/0600 + Windows AppContainer-preserving ACL) ----

(defn- per-package-appcontainer-sid? [^java.security.Principal principal]
  (let [pname (when principal (.getName principal))]
    (and (string? pname)
         (not (re-matches all-app-packages-pattern pname))
         (boolean (re-matches appcontainer-pkg-sid-pattern pname)))))

(defn private-mode-attrs
  "Build NIO FileAttribute array for owner-only permissions on POSIX or Windows ACL."
  [^Path path mode]
  (fs/private-mode-attrs path mode))

(defn child-private-mode-attrs
  "Build NIO FileAttribute array for child directories/files created inside a
  private `<workspace>` root. Sets owner-only PosixFilePermissions on POSIX
  filesystems, and returns an empty FileAttribute array on Windows ACL
  filesystems so NTFS natively inherits `<workspace>`'s owner-only + active
  AppContainer (OI)(CI) ACEs without setting SE_DACL_PROTECTED."
  [^Path path mode]
  (let [views (.supportedFileAttributeViews (.getFileSystem path))]
    (into-array FileAttribute
      (if (contains? views "posix")
        [(PosixFilePermissions/asFileAttribute (PosixFilePermissions/fromString mode))]
        []))))

(defn apply-private-mode!
  "Apply owner-only permissions while preserving existing Windows per-package
  AppContainer SID ACEs on live directories."
  ([^Path path mode] (apply-private-mode! path mode {:created? true}))
  ([^Path path mode {:keys [created? repair?] :or {created? false repair? false}}]
   (let [views (.supportedFileAttributeViews (.getFileSystem path))
         dir? (Files/isDirectory path no-links)]
     (when (or created? repair? (not dir?))
       (cond
         (contains? views "posix")
         (Files/setPosixFilePermissions path (PosixFilePermissions/fromString mode))

         (contains? views "acl")
         (when-let [^AclFileAttributeView view (Files/getFileAttributeView path AclFileAttributeView no-links)]
           (let [owner (fs/current-principal path)
                 existing (try (vec (.getAcl view)) (catch Exception _ []))
                 preserved-appcontainer
                 (if (and dir? (not created?))
                   (filterv (fn [^AclEntry e]
                              (and (= AclEntryType/ALLOW (.type e))
                                   (per-package-appcontainer-sid? (.principal e))))
                            existing)
                   [])
                 owner-ace (fs/owner-acl-entry owner (or dir? (= mode "rwx------")))
                 next-acl (into [owner-ace] preserved-appcontainer)]
             (.setAcl view next-acl))))))
   path))

(defn active-workspace-root
  "Resolve the active concrete workspace root path string from (in precedence order):
  1. `host-workspace-root` (optional, e.g. from `(:workspace/root (cordis/current-host-config))`)
  2. `:workspace/root` entrypoint via `(:entrypoint-value context)`
  3. `:workspace/root` directly on `context`
  Returns a non-blank string or `nil`."
  ([context] (active-workspace-root nil context))
  ([host-workspace-root context]
   (let [non-blank (fn [v]
                     (when (some? v)
                       (let [s (str v)]
                         (when-not (str/blank? s) s))))
         ep (:entrypoint-value context)]
     (or (non-blank host-workspace-root)
         (non-blank (when ep
                      (try (ep :workspace/root)
                           (catch Exception _ nil))))
         (non-blank (:workspace/root context))))))

;; ---- Protected control-plane path overlap checks ----

(defn- norm-compare-path ^String [p]
  (let [raw (or (path->str p) (str p))]
    (if (windows-style-path? raw)
      (normalize-windows-path
        (if (windows-os?)
          (canonicalize-path p)
          raw))
      (let [s (canonicalize-path p)]
        (if (windows-style-path? s)
          (normalize-windows-path s)
          (let [trimmed (strip-trailing-slashes s)]
            (if (#{:macos :windows} (platform))
              (.toLowerCase trimmed Locale/ROOT)
              trimmed)))))))

(defn- path-prefix-or-equal? [^String parent ^String child]
  (or (= parent child)
      (str/starts-with? child (if (= "/" parent) "/" (str parent "/")))))

(defn- join-path-str [base & segs]
  (if (and (string? base) (windows-style-path? base) (not (windows-os?)))
    (str/join "/" (into [(strip-trailing-slashes (str/replace base "\\" "/"))] segs))
    (str (apply io/file base segs))))

(defn- parent-dir-str [^String p]
  (when (and (string? p) (not (str/blank? p)))
    (if (and (windows-style-path? p) (not (windows-os?)))
      (let [norm (normalize-windows-path p)
            idx (.lastIndexOf norm "/")]
        (when (pos? idx)
          (subs norm 0 idx)))
      (some-> (io/file p) .getAbsoluteFile .getParentFile .getPath))))

(defn- env-lookup-raw [env ^String k win?]
  (if (contains? env k)
    (get env k)
    (when win?
      (let [target (.toUpperCase k Locale/ROOT)]
        (some (fn [[ek ev]]
                (when (and (string? ek)
                           (= target (.toUpperCase ^String ek Locale/ROOT)))
                  ev))
              env)))))

(defn protected-paths-from-env
  "Collect host control-plane paths from `env` and optional `opts` that must
  never reside inside the sandbox-writable workspace root. Resolves effective
  defaults for the SQLite conversation store, settings.edn, server-owner
  rendezvous directory, TOOL_EXECUTABLE_DIR, and CORDIS_PLUGIN_PATH entries."
  ([env] (protected-paths-from-env env {}))
  ([env {:keys [store-path os-name user-home]}]
   (let [eff-os (or os-name (System/getProperty "os.name"))
         win? (windows-os? eff-os)
         env-raw (fn [^String k] (env-lookup-raw env k win?))
         g (fn [k] (not-empty (some-> (env-raw k) str str/trim)))
         g-raw (fn [k] (when-let [v (env-raw k)] (not-empty (str v))))
         home (or (not-empty (some-> user-home str str/trim))
                  (not-empty (System/getProperty "user.home")))
         raw-store (when (and (string? store-path) (not (str/blank? store-path))) store-path)
         explicit-conv (or raw-store
                           (g "CORDIS_SERVER_STORE_PATH")
                           (g "CORDIS_CONVERSATIONS_FILE"))
         data-dir-parts (fs/default-data-dir-parts
                          {:os-name eff-os
                           :xdg-data-home (g "XDG_DATA_HOME")
                           :local-appdata (g "LOCALAPPDATA")
                           :appdata (g "APPDATA")
                           :user-home home})
         default-conv (when data-dir-parts
                        (apply join-path-str (conj data-dir-parts "conversations.sqlite3")))
         conv-file (or explicit-conv default-conv)
         explicit-settings (g-raw "CORDIS_SETTINGS_FILE")
         default-settings (when-let [parts (fs/default-config-dir-parts
                                             {:os-name eff-os
                                              :xdg-config-home (g "XDG_CONFIG_HOME")
                                              :appdata (g "APPDATA")
                                              :local-appdata (g "LOCALAPPDATA")
                                              :user-home home})]
                            (apply join-path-str (conj parts "settings.edn")))
         settings-file (or explicit-settings default-settings)
         settings-for-secrets (if (and explicit-settings (= win? (windows-os?)))
                                (try (canonicalize-path explicit-settings)
                                     (catch Exception _ explicit-settings))
                                settings-file)
         explicit-secrets (g-raw "CORDIS_SECRETS_FILE")
         secrets-file (or explicit-secrets
                          (when settings-for-secrets
                            (when-let [sp (parent-dir-str settings-for-secrets)]
                              (join-path-str sp "secrets.enc"))))
         secrets-key-file (when secrets-file (str secrets-file ".key"))
         explicit-runtime (g "CORDIS_SERVER_RUNTIME_DIR")
         runtime-dir (or explicit-runtime
                         (when-let [xdg-rt (g "XDG_RUNTIME_DIR")]
                           (join-path-str xdg-rt "cordis" "servers"))
                         (if win?
                           (when-let [base (fs/default-windows-local-base-parts
                                             {:local-appdata (g "LOCALAPPDATA")
                                              :appdata (g "APPDATA")
                                              :user-home home
                                              :allow-roaming-fallback? true})]
                             (apply join-path-str (conj base "Cordis" "servers")))
                           (when home
                             (join-path-str home ".local" "state" "cordis" "servers"))))
         explicit-runtime-home (g "CORDIS_RUNTIME_HOME")
         runtime-home-dirs (if explicit-runtime-home
                             [{:kind :dir
                               :label "runtime home directory"
                               :path explicit-runtime-home}]
                             (if win?
                               (when-let [base (fs/default-windows-local-base-parts
                                                 {:local-appdata (g "LOCALAPPDATA")
                                                  :user-home home})]
                                 [{:kind :dir
                                   :label "default runtime home directory"
                                   :path (apply join-path-str (conj base "Cordis" "runtimes"))}
                                  {:kind :dir
                                   :label "default Rodeo runtime home directory"
                                   :path (apply join-path-str (conj base "Rodeo" "runtimes"))}])
                               (when data-dir-parts
                                 [{:kind :dir
                                   :label "default runtime home directory"
                                   :path (apply join-path-str (conj data-dir-parts "runtimes"))}])))
         tool-exec-dir (g "TOOL_EXECUTABLE_DIR")
         path-sep (if (= win? (windows-os?)) File/pathSeparator (if win? ";" ":"))
         raw-pp (env-raw "CORDIS_PLUGIN_PATH")
         plugin-path-dirs (when (some? raw-pp)
                            (mapv (fn [^String seg]
                                    {:kind :dir
                                     :label "plugin path directory"
                                     :path (if (empty? seg) "." seg)})
                                  (str/split (str raw-pp) (re-pattern (java.util.regex.Pattern/quote path-sep)) -1)))]
     (vec (concat
            (when conv-file [{:kind :file :label (if explicit-conv "conversation database" "default conversation database") :path conv-file}])
            (when settings-file [{:kind :file :label (if explicit-settings "settings file" "default settings file") :path settings-file}])
            (when secrets-file [{:kind :file :label (if explicit-secrets "secrets store" "default secrets store") :path secrets-file}])
            (when secrets-key-file [{:kind :file :label (if explicit-secrets "secrets key file" "default secrets key file") :path secrets-key-file}])
            (when runtime-dir [{:kind :dir :label (if explicit-runtime "server runtime directory" "default server runtime directory") :path runtime-dir}])
            runtime-home-dirs
            (when tool-exec-dir [{:kind :dir :label "tool executable directory" :path tool-exec-dir}])
            plugin-path-dirs)))))

(defn- lexical-prefix-norms
  "Return normalized comparison paths for every non-root lexical prefix of `path`,
  resolving each prefix's parent via `norm-fn` while keeping the leaf segment
  unresolved (catching symlinks inside `<workspace>` pointing outside)."
  [path norm-fn]
  (let [raw (or (path->str path) (str path))]
    (if (and (windows-style-path? raw) (not (windows-os?)))
      []
      (let [ci? (boolean (#{:macos :windows} (platform)))
            ^Path abs-norm (.normalize (.toAbsolutePath (fs/as-path path)))]
        (loop [^Path pref abs-norm
               acc []]
          (if (nil? pref)
            acc
            (let [^Path parent (.getParent pref)
                  ^Path fname (.getFileName pref)]
              (if (and parent fname)
                (let [parent-norm (norm-fn parent)
                      fname-str (str fname)
                      fname-norm (if ci? (.toLowerCase fname-str Locale/ROOT) fname-str)
                      pref-norm (if (= "/" parent-norm)
                                  (str "/" fname-norm)
                                  (str parent-norm "/" fname-norm))]
                  (recur parent (conj acc pref-norm)))
                acc))))))))

(defn check-no-protected-overlap!
  "Throw if `workspace-path` would expose any protected host control-plane file
  or directory inside the writable workspace, or if `workspace-path` resides inside
  a protected control-plane directory."
  [workspace-path protected-entries]
  (let [memo (java.util.HashMap.)
        norm-fn (fn [p]
                  (let [k (if (instance? Path p) p (str p))]
                    (if (.containsKey memo k)
                      (.get memo k)
                      (let [v (norm-compare-path p)]
                        (.put memo k v)
                        v))))
        ws-norm (norm-fn workspace-path)]
    (doseq [entry protected-entries
            :let [{:keys [kind label path]} (if (map? entry)
                                              entry
                                              {:kind :dir :label "protected host path" :path entry})]
            :when (and (some? path) (not (empty? (str path))))]
      (let [p-norm (norm-fn path)]
        (when (path-prefix-or-equal? ws-norm p-norm)
          (throw (ex-info (str "Workspace root must not contain " (or label "protected host path") ": " path)
                          {:reason :invalid-workspace :workspace (str workspace-path) :protected (str path)})))
        (when (some #(path-prefix-or-equal? ws-norm %) (lexical-prefix-norms path norm-fn))
          (throw (ex-info (str "Workspace root must not contain " (or label "protected host path") ": " path)
                          {:reason :invalid-workspace :workspace (str workspace-path) :protected (str path)})))
        (when (and (= :dir kind) (path-prefix-or-equal? p-norm ws-norm))
          (throw (ex-info (str "Workspace root must not reside inside " (or label "protected host directory") ": " path)
                          {:reason :invalid-workspace :workspace (str workspace-path) :protected (str path)})))))))

;; ---- Workspace root resolution, validation & provisioning ----

(defn resolve-workspace-path
  "Resolve the concrete workspace path from CLI/env/store with safe concrete defaults.
  Precedence:
    1. explicit `:workspace` option (e.g. CLI `--workspace PATH`)
    2. `CORDIS_WORKSPACE` env var
    3. `<parent-of-store>/workspace` when a store path is configured
    4. Platform user data default (`~/.local/share/cordis/workspace` or `%LOCALAPPDATA%\\Cordis\\workspace`)"
  ([] (resolve-workspace-path (into {} (System/getenv)) {}))
  ([env] (resolve-workspace-path env {}))
  ([env {:keys [workspace store-path os-name user-home]}]
   (let [eff-os (or os-name (System/getProperty "os.name"))
         win? (windows-os? eff-os)
         g (fn [k] (not-empty (some-> (env-lookup-raw env k win?) str str/trim)))
         explicit (not-empty (some-> workspace str str/trim))
         env-ws (g "CORDIS_WORKSPACE")
         eff-home (or user-home (System/getProperty "user.home"))
         eff-store (or (when (and (string? store-path) (not (str/blank? store-path))) store-path)
                       (g "CORDIS_SERVER_STORE_PATH")
                       (g "CORDIS_CONVERSATIONS_FILE"))]
     (cond
       explicit explicit
       env-ws env-ws
       eff-store (join-path-str (parent-dir-str eff-store) "workspace")
       :else (when-let [parts (fs/default-data-dir-parts
                                {:os-name eff-os
                                 :xdg-data-home (g "XDG_DATA_HOME")
                                 :local-appdata (g "LOCALAPPDATA")
                                 :appdata (g "APPDATA")
                                 :user-home eff-home})]
               (apply join-path-str (conj parts "workspace")))))))

(defn- resolve-workspace-leaf ^Path [raw-path assert-non-surrogate!]
  (when-not (and (string? raw-path) (not (str/blank? raw-path)) (not (str/includes? raw-path "\u0000")))
    (throw (ex-info "Workspace path must be a non-blank string without NUL bytes"
                    {:reason :invalid-workspace :workspace raw-path})))
  (let [^Path abs-path (.normalize (.toAbsolutePath (.toPath (.getAbsoluteFile (io/file raw-path)))))
        ^Path parent (.getParent abs-path)
        ^Path fname (.getFileName abs-path)]
    (when (or (nil? parent) (nil? fname))
      (throw (ex-info (str "Workspace root must be a regular directory: " abs-path)
                      {:reason :invalid-workspace :path (str abs-path)})))
    (when (Files/isSymbolicLink abs-path)
      (throw (ex-info (str "Workspace root must not be a symbolic link: " abs-path)
                      {:reason :invalid-workspace :path (str abs-path)})))
    (let [[^Path existing-ancestor missing-segments]
          (loop [^Path cur parent
                 missing ()]
            (cond
              (nil? cur)
              (throw (ex-info (str "Workspace parent directory does not exist: " parent)
                              {:reason :invalid-workspace :path (str parent)}))

              (Files/exists cur no-links)
              (do
                (when-not (Files/isDirectory cur follow-links)
                  (throw (ex-info (str "Workspace parent directory must be a regular directory: " cur)
                                  {:reason :invalid-workspace :path (str cur)})))
                [cur missing])

              :else
              (recur (.getParent cur) (conj missing (.getFileName cur)))))
          ^Path real-ancestor (.toRealPath existing-ancestor follow-links)
          ^Path real-parent (reduce (fn [^Path base ^Path seg] (.resolve base seg))
                                    real-ancestor
                                    missing-segments)
          ^Path leaf (.resolve real-parent fname)]
      (when (Files/isSymbolicLink leaf)
        (throw (ex-info (str "Workspace root must not be a symbolic link: " leaf)
                        {:reason :invalid-workspace :path (str leaf)})))
      (when (and (Files/exists leaf no-links) (not (Files/isDirectory leaf no-links)))
        (throw (ex-info (str "Workspace root must be a regular directory: " leaf)
                        {:reason :invalid-workspace :path (str leaf)})))
      (when (and (Files/exists leaf no-links) (ifn? assert-non-surrogate!))
        (assert-non-surrogate! (str leaf)))
      leaf)))

(defn- probe-writable! [^Path dir]
  (when-not (Files/isWritable dir)
    (throw (ex-info (str "Workspace directory is not writable: " dir)
                    {:reason :workspace-not-writable :path (str dir)})))
  (let [^Path probe (.resolve dir (str ".cordis-ws-probe-" (UUID/randomUUID)))]
    (try
      (Files/createFile probe (child-private-mode-attrs probe "rw-------"))
      (catch Throwable e
        (throw (ex-info (str "Workspace directory is not writable: " dir " (" (or (ex-message e) (.getSimpleName (class e))) ")")
                        {:reason :workspace-not-writable :path (str dir)} e)))
      (finally
        (try (Files/deleteIfExists probe) (catch Exception _))))))

(defn ensure-workspace-root!
  "Validate, create (if missing), verify writability, and return the canonical
  path string of the concrete workspace root."
  ([raw-path] (ensure-workspace-root! raw-path {}))
  ([raw-path {:keys [protected-paths assert-non-surrogate!]}]
   (let [^Path leaf (resolve-workspace-leaf raw-path assert-non-surrogate!)
         dyn-win (delay (dynamic-windows-system-roots))
         dyn-posix (delay (dynamic-posix-system-roots))]
     (when (or (system-dir-with-roots? raw-path dyn-win dyn-posix)
               (system-dir-with-roots? leaf dyn-win dyn-posix))
       (throw (ex-info (str "Refusing to use OS/system or home directory as workspace root: " leaf)
                       {:reason :invalid-workspace :path (str leaf)})))
     (when (seq protected-paths)
       (check-no-protected-overlap! leaf protected-paths))
     (let [existed? (Files/exists leaf no-links)]
       (when-not existed?
         (try
           (Files/createDirectories leaf (private-mode-attrs leaf "rwx------"))
           (catch FileAlreadyExistsException _)
           (catch IOException e
             (throw (ex-info (str "Could not create workspace directory: " leaf)
                             {:reason :workspace-not-writable :path (str leaf)} e)))))
       (when-not (and (Files/isDirectory leaf no-links) (not (Files/isSymbolicLink leaf)))
         (throw (ex-info (str "Workspace root must be a regular non-symlink directory: " leaf)
                         {:reason :invalid-workspace :path (str leaf)})))
       (when (ifn? assert-non-surrogate!)
         (assert-non-surrogate! (str leaf)))
       (when-not existed?
         (try (apply-private-mode! leaf "rwx------" {:created? true})
              (catch Exception _)))
       (probe-writable! leaf)
       ;; Keep leaf under real-parent on Windows (preserving OneDrive cloud dirs);
       ;; on POSIX toRealPath(NOFOLLOW_LINKS) equals leaf since parent is already real.
       (if (windows-os?)
         (str leaf)
         (str (.toRealPath leaf no-links)))))))

(defn extract-workspace-arg
  "Extract optional `--workspace PATH` or `--workspace=PATH` from `args` (only before
  any `--` separator when `:stop-at-double-dash?` is true). Returns `{:workspace path-or-nil :args remaining-vec}`."
  ([args] (extract-workspace-arg args {:stop-at-double-dash? false}))
  ([args {:keys [stop-at-double-dash?] :or {stop-at-double-dash? false}}]
   (loop [xs (seq args)
          ws nil
          out []]
     (if-not xs
       {:workspace ws :args out}
       (let [[a & more] xs]
         (cond
           (and stop-at-double-dash? (= "--" a))
           {:workspace ws :args (into out xs)}

           (= "--workspace" a)
           (if (or (empty? more) (str/blank? (str (first more))))
             (throw (ex-info "Missing directory path after --workspace" {:reason :bad-request}))
             (recur (next more) (str (first more)) out))

           (and (string? a) (str/starts-with? a "--workspace="))
           (let [v (subs a (count "--workspace="))]
             (if (str/blank? v)
               (throw (ex-info "Missing directory path after --workspace=" {:reason :bad-request}))
               (recur more v out)))

           :else
           (recur more ws (conj out a))))))))

;; ---- Cross-platform human-readable relative path validation & containment ----

(defn- valid-utf8-byte-length
  "Compute exact UTF-8 byte length of `s` without allocating, returning `-1` if
  `s` contains any unpaired, reversed, or truncated UTF-16 surrogate."
  ^long [^String s]
  (let [len (.length s)]
    (loop [i (int 0)
           n (long 0)]
      (if (>= i len)
        n
        (let [c (.charAt s i)
              code (int c)]
          (cond
            (<= code 0x7F) (recur (unchecked-inc-int i) (unchecked-inc n))
            (<= code 0x7FF) (recur (unchecked-inc-int i) (unchecked-add n 2))
            (Character/isHighSurrogate c)
            (let [j (unchecked-inc-int i)]
              (if (and (< j len) (Character/isLowSurrogate (.charAt s j)))
                (recur (unchecked-inc-int j) (unchecked-add n 4))
                -1))
            (Character/isLowSurrogate c) -1
            :else (recur (unchecked-inc-int i) (unchecked-add n 3))))))))

(defn- utf8-byte-length ^long [^String s]
  (let [n (valid-utf8-byte-length s)]
    (if (neg? n)
      (alength (.getBytes s StandardCharsets/UTF_8))
      n)))

(defn- valid-segment? [^String seg]
  (and (string? seg)
       (not (str/blank? seg))
       (= seg (str/trim seg))
       (not (#{"." ".."} seg))
       (not (str/ends-with? seg "."))
       (not (str/ends-with? seg " "))
       (not (re-find #"[<>:\"/\\|?*\p{Cntrl}]" seg))
       (let [lower (.toLowerCase seg Locale/ROOT)
             base (first (str/split lower #"\." 2))
             blen (valid-utf8-byte-length seg)]
         (and (>= blen 0)
              (<= blen max-segment-utf8-bytes)
              (not (some #(str/starts-with? lower %) reserved-internal-prefixes))
              (not (contains? windows-reserved-names base))))))

(defn normalize-rel-path
  "Validate and normalize a workspace-relative path using forward slashes (`/`).
  Rejects absolute paths, leading/trailing whitespace, drive letters, UNC paths,
  backslashes, `..`, Windows reserved device names (CON/PRN/AUX/NUL/COM1-9/LPT1-9),
  trailing dots/spaces, and internal control prefixes (`.cordis*`, `.edit*`,
  `.search-index*`, `.tmp-*`)."
  ^String [raw]
  (when-not (and (string? raw) (not (str/blank? raw)))
    (throw (ex-info "Expected a non-blank workspace-relative file path" {:reason :bad-request})))
  (when-not (= raw (str/trim raw))
    (throw (ex-info (str "Workspace-relative path must not have leading or trailing whitespace: " (pr-str raw))
                    {:reason :bad-request :path raw})))
  (let [s raw]
    (when (or (str/starts-with? s "/")
              (str/ends-with? s "/")
              (str/includes? s "\\")
              (str/includes? s "\u0000")
              (re-find #"^[A-Za-z]:" s))
      (throw (ex-info (str "Invalid workspace-relative path: " raw) {:reason :bad-request :path raw})))
    (let [segments (str/split s #"/" -1)]
      (when-not (and (seq segments) (every? valid-segment? segments))
        (throw (ex-info (str "Invalid workspace-relative path segment in: " raw) {:reason :bad-request :path raw})))
      (let [joined (str/join "/" segments)]
        (when (> (utf8-byte-length joined) max-rel-path-utf8-bytes)
          (throw (ex-info (str "Workspace-relative path exceeds " max-rel-path-utf8-bytes " UTF-8 bytes")
                          {:reason :bad-request :path raw})))
        joined))))

(defn valid-rel-path? [raw]
  (try
    (boolean (normalize-rel-path raw))
    (catch clojure.lang.ExceptionInfo _ false)))

(defn rel-path-lower ^String [^String rel-path]
  (.toLowerCase (normalize-rel-path rel-path) Locale/ROOT))

(defn display-name-of ^String [^String rel-path]
  (let [norm (normalize-rel-path rel-path)]
    (last (str/split norm #"/"))))

(defn- split-stem-ext [^String filename]
  (let [idx (.lastIndexOf filename (int \.))]
    (if (and (pos? idx) (< idx (dec (.length filename))))
      [(subs filename 0 idx) (subs filename idx)]
      [filename ""])))

(defn- truncate-utf8 ^String [^String s ^long max-bytes]
  (cond
    (<= max-bytes 0) ""
    (<= (utf8-byte-length s) max-bytes) s
    :else
    (let [len (.length s)]
      (loop [idx (int 0)
             bytes-used (long 0)]
        (if (>= idx len)
          s
          (let [cp (.codePointAt s idx)
                cc (Character/charCount cp)
                cp-bytes (long (cond
                                 (<= cp 0x7F) 1
                                 (<= cp 0x7FF) 2
                                 (<= cp 0xFFFF) 3
                                 :else 4))
                next-bytes (unchecked-add bytes-used cp-bytes)]
            (if (> next-bytes max-bytes)
              (subs s 0 idx)
              (recur (int (+ idx cc)) next-bytes))))))))

(defn- strip-trailing-dots-spaces ^String [^String s]
  (str/replace s #"[. ]+$" ""))

(defn- clean-truncated-ext ^String [^String ext ^long max-bytes]
  (let [t (strip-trailing-dots-spaces (truncate-utf8 ext max-bytes))]
    (if (= "." t) "" t)))

(defn- strip-unpaired-surrogates ^String [^String s]
  (let [len (.length s)
        sb (StringBuilder. len)]
    (loop [i (int 0)]
      (if (>= i len)
        (.toString sb)
        (let [c (.charAt s i)]
          (cond
            (Character/isHighSurrogate c)
            (let [j (unchecked-inc-int i)]
              (if (and (< j len) (Character/isLowSurrogate (.charAt s j)))
                (do (.append sb c)
                    (.append sb (.charAt s j))
                    (recur (unchecked-inc-int j)))
                (do (.append sb \_)
                    (recur j))))

            (Character/isLowSurrogate c)
            (do (.append sb \_)
                (recur (unchecked-inc-int i)))

            :else
            (do (.append sb c)
                (recur (unchecked-inc-int i)))))))))

(defn- protect-reserved-filename ^String [^String s]
  (let [lower (.toLowerCase s Locale/ROOT)
        base (first (str/split lower #"\." 2))]
    (cond
      (str/blank? s) "upload"
      (or (str/starts-with? s ".")
          (some #(str/starts-with? lower %) reserved-internal-prefixes)
          (contains? windows-reserved-names base))
      (str "file_" s)
      :else s)))

(defn sanitize-upload-filename
  "Sanitize an untrusted browser/OS upload filename into a single valid,
  cross-platform workspace-relative filename segment that always satisfies
  `valid-rel-path?` within `max-bytes` UTF-8 bytes (default `max-rel-path-utf8-bytes`).
  Strips directory components, normalizes exotic Unicode spaces (e.g. macOS
  U+202F narrow no-break space) to ASCII space, replaces illegal/control
  characters with `_`, trims trailing dots/spaces, prefixes leading-dot,
  internal-control, and Windows reserved device names while preserving
  extensions, and safely truncates UTF-8 byte length on codepoint boundaries."
  (^String [raw]
   (sanitize-upload-filename raw max-rel-path-utf8-bytes))
  (^String [raw ^long max-bytes]
   (let [budget (long (max 16 (min max-segment-utf8-bytes max-bytes)))]
     (if-not (and (string? raw) (not (str/blank? raw)))
       "upload"
       (let [clean-surrogates (strip-unpaired-surrogates raw)
             parts (remove str/blank? (str/split clean-surrogates #"[/\\]+"))
             base (or (last parts) "")
             normalized-spaces (str/replace base #"[\u00A0\u2000-\u200A\u202F\u205F\u3000]" " ")
             safe-chars (str/replace normalized-spaces #"[<>:\"/\\|?*\p{Cntrl}]" "_")
             trimmed (strip-trailing-dots-spaces (str/trim safe-chars))
             protected (protect-reserved-filename trimmed)
             fitted (if (<= (utf8-byte-length protected) budget)
                      protected
                      (let [[stem ext] (split-stem-ext protected)
                            max-ext (min 32 (max 0 (- budget 8)))
                            eff-ext (if (<= (utf8-byte-length ext) max-ext)
                                      ext
                                      (clean-truncated-ext ext max-ext))
                            stem-budget (max 1 (- budget (utf8-byte-length eff-ext)))
                            eff-stem (-> stem
                                         (truncate-utf8 stem-budget)
                                         str/trim
                                         strip-trailing-dots-spaces)
                            eff-stem (if (str/blank? eff-stem) "upload" eff-stem)
                            cand (protect-reserved-filename (str eff-stem eff-ext))]
                        (if (<= (utf8-byte-length cand) budget)
                          cand
                          (let [prefix "file_"
                                rem-budget (max 1 (- budget (utf8-byte-length prefix) (utf8-byte-length eff-ext)))
                                s2 (-> eff-stem (truncate-utf8 rem-budget) str/trim strip-trailing-dots-spaces)]
                            (str prefix (if (str/blank? s2) "upload" s2) eff-ext)))))]
         (if (and (valid-rel-path? fitted) (<= (utf8-byte-length fitted) budget))
           fitted
           "upload"))))))

(defn disambiguate-rel-path
  "Given a valid normalized `rel-path` and predicate `taken?` (invoked with
  lowercased `rel-path`), return the first available case-insensitive path:
  `rel-path`, then `<dir>/<stem>-2<ext>`, `<dir>/<stem>-3<ext>`, etc."
  ^String [rel-path taken?]
  (let [norm (normalize-rel-path rel-path)]
    (if-not (taken? (.toLowerCase norm Locale/ROOT))
      norm
      (let [parts (str/split norm #"/")
            dir-parts (butlast parts)
            dir-prefix (when (seq dir-parts) (str (str/join "/" dir-parts) "/"))
            filename (last parts)
            [stem ext] (split-stem-ext filename)
            dir-bytes (if dir-prefix (utf8-byte-length dir-prefix) 0)
            avail (min max-segment-utf8-bytes (- max-rel-path-utf8-bytes dir-bytes))
            ext-bytes (utf8-byte-length ext)
            stem-bytes (utf8-byte-length stem)]
        (loop [n 2]
          (when (> n 100000)
            (throw (ex-info "Too many files with the same name in workspace" {:reason :conflict :path norm})))
          (let [suffix (str "-" n)
                suffix-bytes (utf8-byte-length suffix)
                remaining (- avail suffix-bytes)]
            (when (neg? remaining)
              (throw (ex-info "Workspace-relative path is too long to disambiguate" {:reason :conflict :path norm})))
            (let [[eff-stem eff-ext]
                  (let [stem-room (- remaining ext-bytes)]
                    (if (pos? stem-room)
                      (let [s (strip-trailing-dots-spaces (truncate-utf8 stem stem-room))]
                        (if (not (empty? s))
                          [s ext]
                          (let [s-budget (min stem-bytes remaining (max 4 (min 16 (quot remaining 2))))
                                s2 (strip-trailing-dots-spaces (truncate-utf8 stem s-budget))
                                e2 (clean-truncated-ext ext (- remaining (utf8-byte-length s2)))]
                            [s2 e2])))
                      (let [s-budget (min stem-bytes remaining (max 1 (min 16 (quot remaining 2))))
                            s2 (strip-trailing-dots-spaces (truncate-utf8 stem s-budget))
                            s3 (if (and (empty? s2) (pos? stem-bytes) (>= remaining 4))
                                 (strip-trailing-dots-spaces (truncate-utf8 stem (min stem-bytes remaining)))
                                 s2)
                            e2 (clean-truncated-ext ext (- remaining (utf8-byte-length s3)))]
                        [s3 e2])))
                  cand-name (str eff-stem suffix eff-ext)
                  cand (str dir-prefix cand-name)]
              (if (and (valid-rel-path? cand)
                       (not (taken? (.toLowerCase cand Locale/ROOT))))
                cand
                (recur (inc n))))))))))

(defn regular-workspace-file?
  "Return true if `path` (already verified non-surrogate) is a regular file.
  On Windows, also treats non-directory, non-symlink `isOther()` entries as
  regular files so hydrated OneDrive cloud files (classified as `isOther()`
  by the JDK due to cloud reparse tags) are recognized consistently."
  ([^Path path] (regular-workspace-file? path (windows-os?)))
  ([^Path path win?]
   (if-not win?
     (Files/isRegularFile path no-links)
     (try
       (let [^BasicFileAttributes attrs (Files/readAttributes path BasicFileAttributes no-links)]
         (boolean
           (or (.isRegularFile attrs)
               (and (.isOther attrs)
                    (not (.isDirectory attrs))
                    (not (.isSymbolicLink attrs))))))
       (catch Exception _ false)))))

(defn- safe-real-path ^Path [^Path p ^"[Ljava.nio.file.LinkOption;" opts norm]
  (try
    (.toRealPath p opts)
    (catch IOException e
      (throw (ex-info "Path escapes workspace root" {:reason :forbidden :path norm} e)))))

(defn resolve-contained-path!
  "Resolve `rel-path` inside `workspace-root`, verifying symlink-free and
  reparse-point-free containment at every segment."
  (^Path [workspace-root rel-path]
   (resolve-contained-path! workspace-root rel-path {}))
  (^Path [workspace-root rel-path {:keys [assert-non-surrogate! must-exist?]
                                   :or {must-exist? false}}]
   (let [norm (normalize-rel-path rel-path)
         ^Path root (fs/as-path workspace-root)]
     (when-not (and (Files/isDirectory root no-links) (not (Files/isSymbolicLink root)))
       (throw (ex-info "Workspace root is unavailable" {:reason :not-found :path (str root)})))
     (when (ifn? assert-non-surrogate!)
       (assert-non-surrogate! (str root)))
     (let [win? (windows-os?)
           use-real-win? (and win? (not (ifn? assert-non-surrogate!)))
           ^Path real-root (cond
                             (not win?) (safe-real-path root no-links norm)
                             use-real-win? (safe-real-path root follow-links norm)
                             :else (.normalize (.toAbsolutePath root)))
           segs (str/split norm #"/")
           ^Path target
           (loop [cur root
                  [seg & more] segs]
             (if-not seg
               cur
               (let [^Path nxt (.resolve cur ^String seg)]
                 (when (Files/isSymbolicLink nxt)
                   (throw (ex-info "Symlink entries are forbidden inside workspace"
                                   {:reason :forbidden :path norm})))
                 (when (Files/exists nxt no-links)
                   (if (ifn? assert-non-surrogate!)
                     (assert-non-surrogate! (str nxt))
                     (when use-real-win?
                       (let [^Path real-nxt (safe-real-path nxt follow-links norm)]
                         (when-not (.startsWith real-nxt real-root)
                           (throw (ex-info "Path escapes workspace root" {:reason :forbidden :path norm}))))))
                   (when (and (seq more) (not (Files/isDirectory nxt no-links)))
                     (throw (ex-info "Expected a directory segment inside workspace"
                                     {:reason :forbidden :path norm}))))
                 (recur nxt more))))]
       (when (and must-exist? (not (regular-workspace-file? target)))
         (throw (ex-info "Workspace file not found" {:reason :not-found :path norm})))
       (when (Files/exists target no-links)
         (let [^Path real-target (cond
                                   (not win?) (safe-real-path target no-links norm)
                                   use-real-win? (safe-real-path target follow-links norm)
                                   :else (.normalize (.toAbsolutePath target)))]
           (when-not (.startsWith real-target real-root)
             (throw (ex-info "Path escapes workspace root" {:reason :forbidden :path norm})))))
       target))))
