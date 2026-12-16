;; Per-user AES-256-GCM encrypted secret storage for Cordis plugins (:secrets/store).
;; Uses a single 256-bit master key provisioned by the native OS credential store
;; (macOS Keychain / Windows DPAPI via CORDIS_SECRETS_KEY) or a 0600/user-ACL fallback keyfile.
(require '[clojure.data.json :as json]
         '[clojure.java.io :as io]
         '[clojure.string :as str]
         '[cordis.fs :as fs])
(import '[java.io ByteArrayOutputStream]
        '[java.nio ByteBuffer]
        '[java.nio.channels FileChannel]
        '[java.nio.charset CodingErrorAction StandardCharsets]
        '[java.nio.file FileAlreadyExistsException Files LinkOption
                        NoSuchFileException OpenOption Path StandardOpenOption]
        '[java.nio.file.attribute BasicFileAttributes]
        '[java.security GeneralSecurityException SecureRandom]
        '[java.util Base64]
        '[javax.crypto Cipher]
        '[javax.crypto.spec GCMParameterSpec SecretKeySpec])

(def ^:private ^SecureRandom secure-random (SecureRandom.))
(def ^:private aad-bytes (.getBytes "cordis.secrets.v1" StandardCharsets/UTF_8))
(def ^:private gcm-iv-bytes 12)
(def ^:private gcm-tag-bits 128)
(def ^:private key-bytes-len 32)
(def ^:private max-keyfile-bytes 4096)
(def ^:private ^"[Ljava.nio.file.LinkOption;" no-links
  (into-array LinkOption [LinkOption/NOFOLLOW_LINKS]))
(def ^:private ^"[Ljava.nio.file.OpenOption;" read-nofollow-opts
  (into-array OpenOption [StandardOpenOption/READ LinkOption/NOFOLLOW_LINKS]))

(defn- path-lock [^Path path]
  (fs/path-lock-stripe (fs/lock-sibling-path path)))

(defn- raw-secrets-target
  "Select the raw (un-canonicalized) lexical target for secrets storage,
  preserving all lexical ancestors and settings leaf symlinks for top-down
  hop-by-hop verification."
  [{:keys [file os-name secrets-file settings-file xdg-config-home appdata local-appdata user-home]}]
  (let [os-name (or os-name (System/getProperty "os.name"))
        secrets-file (let [v (or file secrets-file (System/getenv "CORDIS_SECRETS_FILE"))]
                       (if (string? v) (not-empty v) v))
        settings-file (let [v (or settings-file (System/getenv "CORDIS_SETTINGS_FILE"))]
                        (if (string? v) (not-empty v) v))]
    (cond
      secrets-file
      {:kind :direct
       :raw-path (.toAbsolutePath (fs/as-path secrets-file))}

      settings-file
      {:kind :settings-sibling
       :raw-settings (.toAbsolutePath (fs/as-path settings-file))}

      :else
      (let [parts (fs/default-config-dir-parts
                    {:os-name os-name
                     :xdg-config-home (or xdg-config-home (System/getenv "XDG_CONFIG_HOME"))
                     :appdata (or appdata (System/getenv "APPDATA"))
                     :local-appdata (or local-appdata (System/getenv "LOCALAPPDATA"))
                     :user-home (or user-home (System/getProperty "user.home"))})]
        {:kind :direct
         :raw-path (.toAbsolutePath (.toPath ^java.io.File (apply io/file (conj (vec parts) "secrets.enc"))))}))))

(defn- resolve-secrets-path
  ([] (resolve-secrets-path {}))
  ([opts]
   (let [{:keys [kind ^Path raw-path ^Path raw-settings]} (raw-secrets-target opts)]
     (if (= :settings-sibling kind)
       (fs/resolve-with-real-ancestor
         (.resolveSibling (fs/resolve-with-real-ancestor raw-settings false) "secrets.enc")
         true)
       (fs/resolve-with-real-ancestor raw-path true)))))

(defn- key-fallback-path ^Path [^Path file]
  (.resolveSibling file (str (.getFileName file) ".key")))

(defn- decode-master-key ^bytes [^String b64]
  (let [trimmed (some-> b64 str/trim)]
    (when (str/blank? trimmed)
      (throw (ex-info "Secrets master key must be non-blank" {:reason :invalid-key})))
    (let [^bytes raw (try
                       (.decode (Base64/getDecoder) trimmed)
                       (catch IllegalArgumentException e
                         (throw (ex-info "Invalid base64 secrets master key" {:reason :invalid-key} e))))]
      (when-not (= key-bytes-len (alength raw))
        (throw (ex-info (str "Secrets master key must decode to " key-bytes-len " bytes")
                        {:reason :invalid-key :length (alength raw)})))
      raw)))

(defn- validate-existing-keyfile! [^Path kp]
  (when-let [^Path parent (.getParent kp)]
    (when-not (fs/parent-chain-safe? parent)
      (throw (ex-info (str "Refusing to use secrets keyfile in unsafe parent directory: " parent)
                      {:reason :insecure-keyfile :path (str kp)}))))
  (when (or (fs/symlink-or-junction? kp)
            (not (Files/isRegularFile kp no-links)))
    (throw (ex-info (str "Refusing to read non-regular or symlink secrets keyfile: " kp)
                    {:reason :insecure-keyfile :path (str kp)})))
  (when-not (fs/private-access? kp)
    (throw (ex-info (str "Refusing to read secrets keyfile without owner-only permissions: " kp)
                    {:reason :insecure-keyfile :path (str kp)}))))

(defn- decode-utf8-strict ^String [^bytes raw]
  (let [decoder (-> StandardCharsets/UTF_8
                    (.newDecoder)
                    (.onMalformedInput CodingErrorAction/REPORT)
                    (.onUnmappableCharacter CodingErrorAction/REPORT))]
    (.toString (.decode decoder (ByteBuffer/wrap raw)))))

(defn- read-channel-utf8
  (^String [^FileChannel ch] (read-channel-utf8 ch nil nil))
  (^String [^FileChannel ch max-bytes path-for-err]
   (let [out (ByteArrayOutputStream.)
         buf (ByteBuffer/allocate (if (and max-bytes (< (long max-bytes) 8192)) 256 8192))
         limit (when max-bytes (long max-bytes))]
     (loop [total (long 0)]
       (.clear buf)
       (let [n (.read ch buf)]
         (when (pos? n)
           (let [next-total (+ total n)]
             (when (and limit (> next-total limit))
               (throw (ex-info (str "Secrets keyfile exceeds maximum size (" limit " bytes): " path-for-err)
                               {:reason :insecure-keyfile :path (str path-for-err)})))
             (.write out (.array buf) 0 n)
             (recur next-total)))))
     (decode-utf8-strict (.toByteArray out)))))

(defn- read-keyfile-string [^Path kp]
  (validate-existing-keyfile! kp)
  (fs/retry-transient-io
    5
    (fn []
      (try
        (with-open [ch (FileChannel/open kp read-nofollow-opts)]
          (validate-existing-keyfile! kp)
          (read-channel-utf8 ch max-keyfile-bytes kp))
        (catch java.io.IOException e
          (if (or (fs/symlink-or-junction? kp)
                  (and (Files/exists kp no-links) (not (Files/isRegularFile kp no-links))))
            (throw (ex-info (str "Refusing to read non-regular or symlink secrets keyfile: " kp)
                            {:reason :insecure-keyfile :path (str kp)} e))
            (throw e)))))))

(defn- publish-keyfile-exclusive!
  "Atomically publish private keyfile `kp` from pre-populated, fsynced, verified
  private `tmp` via hard link (complete-file, non-replacing). Never overwrites an
  existing `kp` and never publishes a partial/empty keyfile."
  [^Path tmp ^Path kp]
  (try
    (Files/createLink kp tmp)
    (when-not (fs/private-access? kp)
      (throw (ex-info (str "Could not enforce owner-only permissions on secrets keyfile: " kp)
                      {:reason :insecure-keyfile :path (str kp)})))
    true
    (catch FileAlreadyExistsException e (throw e))
    (catch UnsupportedOperationException e
      (throw (ex-info (str "Filesystem does not support atomic non-replacing keyfile publication: " kp)
                      {:reason :insecure-keyfile :path (str kp)} e)))
    (catch java.io.IOException e
      (if (Files/exists kp no-links)
        (throw (FileAlreadyExistsException. (str kp)))
        (throw (ex-info (str "Filesystem does not support atomic non-replacing keyfile publication: " kp)
                        {:reason :insecure-keyfile :path (str kp)} e))))))

(defn- read-or-create-keyfile! ^bytes [^Path secrets-path create?]
  (let [kp (key-fallback-path secrets-path)]
    (if (Files/exists kp no-links)
      (decode-master-key (read-keyfile-string kp))
      (when create?
        (let [^Path parent
              (try
                (fs/resolve-verified-parent! kp)
                (catch clojure.lang.ExceptionInfo e
                  (throw (ex-info (str "Refusing to create secrets keyfile in unsafe parent directory: " (.getParent kp))
                                  {:reason :insecure-keyfile :path (str kp)} e))))
              kp (.resolve parent (.getFileName kp))]
          (let [private-attrs (fs/private-file-mode kp "rw-------")
                raw (byte-array key-bytes-len)
                _ (.nextBytes secure-random raw)
                b64 (.encodeToString (Base64/getEncoder) raw)
                payload (.getBytes (str b64 "\n") StandardCharsets/UTF_8)
                tmp (Files/createTempFile parent ".secrets-key-" ".tmp" private-attrs)]
            (try
              (fs/apply-private-file-mode! tmp)
              (when-not (fs/private-access? tmp)
                (throw (ex-info (str "Could not enforce owner-only permissions on temporary secrets keyfile: " tmp)
                                {:reason :insecure-keyfile :path (str kp)})))
              (fs/write-and-force! tmp payload)
              (try
                (publish-keyfile-exclusive! tmp kp)
                raw
                (catch FileAlreadyExistsException _
                  (decode-master-key (read-keyfile-string kp))))
              (finally
                (try (Files/deleteIfExists tmp) (catch Exception _))))))))))

(defn- resolve-master-key ^bytes [^Path secrets-path {:keys [master-key]} create?]
  (let [configured (or (when (string? master-key) (not-empty (str/trim master-key)))
                       (when (nil? master-key) (not-empty (some-> (System/getenv "CORDIS_SECRETS_KEY") str/trim))))]
    (cond
      configured (decode-master-key configured)
      (bytes? master-key) (if (= key-bytes-len (alength ^bytes master-key))
                            master-key
                            (throw (ex-info (str "Secrets master key must be " key-bytes-len " bytes")
                                            {:reason :invalid-key})))
      :else (read-or-create-keyfile! secrets-path create?))))

(defn- encrypt-map ^bytes [^bytes key-bytes data-map]
  (let [iv (byte-array gcm-iv-bytes)
        _ (.nextBytes secure-random iv)
        cipher (Cipher/getInstance "AES/GCM/NoPadding")
        _ (.init cipher Cipher/ENCRYPT_MODE (SecretKeySpec. key-bytes "AES") (GCMParameterSpec. gcm-tag-bits iv))
        _ (.updateAAD cipher ^bytes aad-bytes)
        plain (.getBytes ^String (json/write-str data-map) StandardCharsets/UTF_8)
        ct (.doFinal cipher plain)
        enc (Base64/getEncoder)
        envelope {:v 1
                  :alg "AES-256-GCM"
                  :iv (.encodeToString enc iv)
                  :ct (.encodeToString enc ct)}]
    (.getBytes ^String (json/write-str envelope) StandardCharsets/UTF_8)))

(defn- decrypt-map [^bytes key-bytes ^String raw-json]
  (let [env (try (json/read-str raw-json :key-fn keyword)
                 (catch Exception e
                   (throw (ex-info "Corrupted secrets store JSON" {:reason :corrupt-secrets} e))))
        _ (when-not (and (map? env) (= 1 (:v env)) (= "AES-256-GCM" (:alg env))
                         (string? (:iv env)) (string? (:ct env)))
            (throw (ex-info "Unsupported or malformed secrets store envelope" {:reason :corrupt-secrets})))
        dec (Base64/getDecoder)
        [^bytes iv ^bytes ct] (try
                                [(.decode dec ^String (:iv env))
                                 (.decode dec ^String (:ct env))]
                                (catch IllegalArgumentException e
                                  (throw (ex-info "Invalid base64 encoding in secrets store" {:reason :corrupt-secrets} e))))]
    (when-not (= gcm-iv-bytes (alength ^bytes iv))
      (throw (ex-info "Invalid IV length in secrets store" {:reason :corrupt-secrets})))
    (try
      (let [cipher (Cipher/getInstance "AES/GCM/NoPadding")
            _ (.init cipher Cipher/DECRYPT_MODE (SecretKeySpec. key-bytes "AES") (GCMParameterSpec. gcm-tag-bits iv))
            _ (.updateAAD cipher ^bytes aad-bytes)
            plain (.doFinal cipher ct)
            parsed (json/read-str (String. plain StandardCharsets/UTF_8))]
        (if (map? parsed) parsed {}))
      (catch GeneralSecurityException e
        (throw (ex-info "Could not decrypt secrets store (wrong key or tampered file)"
                        {:reason :decrypt-failed} e))))))

(defn- has-configured-master-key? [{:keys [master-key]}]
  (boolean
    (or (and (string? master-key) (not (str/blank? master-key)))
        (and (nil? master-key) (not (str/blank? (System/getenv "CORDIS_SECRETS_KEY"))))
        (bytes? master-key))))

(defn- verify-lexical-parent!
  "Verify every lexical ancestor and symlink hop of `target` top-down without
  pre-canonicalizing away unsafe ancestors. For `:settings-sibling`, also
  walks any symlink hops on the settings leaf file itself before deriving
  its sibling `secrets.enc`.
  When `create-missing?` is true, creates missing subdirectories under verified
  canonical ancestors and returns the verified canonical file `Path`.
  When `create-missing?` is false, returns the verified canonical file `Path`
  or `:missing` on confirmed `NoSuchFileException`."
  [{:keys [kind ^Path raw-path ^Path raw-settings]} create-missing? unsafe-reason]
  (let [err-path (or raw-path raw-settings)
        parent-res
        (try
          (if (= :settings-sibling kind)
            (fs/resolve-verified-file-parent! raw-settings create-missing?)
            (if create-missing?
              (fs/resolve-verified-parent! raw-path)
              (fs/verify-existing-parent-chain! raw-path)))
          (catch clojure.lang.ExceptionInfo e
            (if (= :forbidden (:reason (ex-data e)))
              (throw (ex-info (ex-message e) {:reason unsafe-reason :path (str err-path)} e))
              (throw e)))
          (catch java.io.IOException e
            (throw (ex-info (str "Could not access secrets parent directory for " err-path ": " (ex-message e))
                            {} e))))]
    (if (= :missing parent-res)
      :missing
      (let [^Path parent-dir parent-res]
        (if (= :settings-sibling kind)
          (.resolve parent-dir "secrets.enc")
          (.resolve parent-dir (.getFileName raw-path)))))))

(defn- check-regular-secrets-file! [^Path path cause]
  (when (or (fs/symlink-or-junction? path)
            (and (Files/exists path no-links) (not (Files/isRegularFile path no-links))))
    (throw (ex-info (str "Refusing to read non-regular or symlink secrets file: " path)
                    {:reason :insecure-secrets :path (str path)} cause))))

(defn- read-pinned-file
  "Read the exact pinned canonical `path` (not following links), verifying its
  parent chain before and after open."
  [^Path path]
  (let [^Path parent (.getParent path)]
    (when (and parent (not (fs/parent-chain-safe? parent)))
      (throw (ex-info (str "Refusing to read secrets file in unsafe parent directory: " parent)
                      {:reason :insecure-secrets :path (str path)})))
    (check-regular-secrets-file! path nil)
    (try
      (fs/retry-transient-io
        5
        (fn []
          (when (and parent (not (fs/parent-chain-safe? parent)))
            (throw (ex-info (str "Refusing to read secrets file in unsafe parent directory: " parent)
                            {:reason :insecure-secrets :path (str path)})))
          (try
            (with-open [ch (FileChannel/open path read-nofollow-opts)]
              (when (and parent (not (fs/parent-chain-safe? parent)))
                (throw (ex-info (str "Secrets parent became unsafe during read: " parent)
                                {:reason :insecure-secrets :path (str path)})))
              (check-regular-secrets-file! path nil)
              [::ok (read-channel-utf8 ch) path])
            (catch NoSuchFileException _ [::missing nil]))))
      (catch clojure.lang.ExceptionInfo e (throw e))
      (catch Exception e
        (check-regular-secrets-file! path e)
        (throw (ex-info (str "Could not read secrets file " path ": " (ex-message e)) {} e))))))

(defn- read-raw-file [target]
  (let [verified (verify-lexical-parent! target false :insecure-secrets)]
    (if (= :missing verified)
      [::missing nil]
      (read-pinned-file ^Path verified))))

(defn- read-all-unlocked [target opts]
  (let [[status content ^Path verified-path] (read-raw-file target)]
    (if (= ::missing status)
      {}
      (if-let [key-bytes (resolve-master-key verified-path opts false)]
        (decrypt-map key-bytes content)
        (throw (ex-info "Secrets store exists but master key is missing" {:reason :missing-key}))))))

(defn- validate-secret-key! [k]
  (when-not (and (string? k) (not (str/blank? k)) (<= (count k) 256) (not (str/includes? k "\u0000")))
    (throw (ex-info "Expected a non-blank string secret key" {:reason :bad-request :key k})))
  k)

(defn- get-secret
  ([k] (get-secret k {}))
  ([k opts]
   (validate-secret-key! k)
   (let [target (raw-secrets-target opts)
         verified (verify-lexical-parent! target false :insecure-secrets)]
     (if (= :missing verified)
       nil
       (locking (path-lock ^Path verified)
         (get (read-all-unlocked target opts) k))))))

(defn- list-secret-keys
  ([] (list-secret-keys {}))
  ([opts]
   (let [target (raw-secrets-target opts)
         verified (verify-lexical-parent! target false :insecure-secrets)]
     (if (= :missing verified)
       []
       (locking (path-lock ^Path verified)
         (vec (sort (keys (read-all-unlocked target opts)))))))))

(defn- mutate-secrets!
  "Serialized read-modify-write under the cross-process lock. Verifies the full
  lexical parent chain top-down before locking or creating directories, then
  re-verifies under the lock that the lexical target still resolves to the exact
  locked canonical path (retrying on alias change) and pins both read and write
  to that locked path."
  [target opts create-missing? update-fn]
  (let [unsafe-reason (if (has-configured-master-key? opts) :insecure-secrets :insecure-keyfile)]
    (loop [attempt 0]
      (let [verified (verify-lexical-parent! target create-missing? unsafe-reason)]
        (if (= :missing verified)
          (second (update-fn {} nil false))
          (let [^Path path verified
                res (fs/with-locked-file path
                      (fn []
                        (let [reverified (verify-lexical-parent! target false unsafe-reason)]
                          (if (not= reverified path)
                            ::path-changed
                            (let [[status content] (read-pinned-file path)]
                              (if (= ::missing status)
                                (if-not create-missing?
                                  [::done (second (update-fn {} nil false))]
                                  (let [key-bytes (resolve-master-key path opts true)
                                        [next-map ret write?] (update-fn {} key-bytes true)]
                                    (when write?
                                      (fs/atomic-write-private! path (encrypt-map key-bytes next-map)
                                                                ".secrets-" ".enc" {:require-acl? true}))
                                    [::done ret]))
                                (if-let [key-bytes (resolve-master-key path opts false)]
                                  (let [existing (decrypt-map key-bytes content)
                                        [next-map ret write?] (update-fn existing key-bytes true)]
                                    (when write?
                                      (fs/atomic-write-private! path (encrypt-map key-bytes next-map)
                                                                ".secrets-" ".enc" {:require-acl? true}))
                                    [::done ret])
                                  (throw (ex-info "Secrets store exists but master key is missing" {:reason :missing-key})))))))))]
            (if (= ::path-changed res)
              (if (< attempt 5)
                (recur (inc attempt))
                (throw (ex-info (str "Secrets store path changed concurrently while acquiring lock: " path)
                                {:reason :concurrent-path-change :path (str path)})))
              (second res))))))))

(defn- put-secret!
  ([k v] (put-secret! k v {}))
  ([k v opts]
   (validate-secret-key! k)
   (mutate-secrets! (raw-secrets-target opts) opts true
                    (fn [existing _ _] [(assoc existing k v) v true]))))

(defn- delete-secret!
  ([k] (delete-secret! k {}))
  ([k opts]
   (validate-secret-key! k)
   (mutate-secrets! (raw-secrets-target opts) opts false
                    (fn [existing _ exists?]
                      (if (and exists? (contains? existing k))
                        [(dissoc existing k) true true]
                        [existing false false])))))

(defn- update-secret!
  ([k f] (update-secret! k f {}))
  ([k f opts]
   (validate-secret-key! k)
   (mutate-secrets! (raw-secrets-target opts) opts true
                    (fn [existing _ _]
                      (let [next-val (f (get existing k))
                            updated (if (nil? next-val) (dissoc existing k) (assoc existing k next-val))]
                        [updated next-val true])))))

(def ^:private secrets-api
  {:get get-secret
   :put! put-secret!
   :delete! delete-secret!
   :update! update-secret!
   :list-keys list-secret-keys
   :resolve-path resolve-secrets-path})

{:provides {:secrets/store secrets-api}
 :options {:secrets/store {:accepts? map?}}}
