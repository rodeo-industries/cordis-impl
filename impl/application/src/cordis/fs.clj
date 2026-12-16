(ns cordis.fs
  "Shared cross-platform host filesystem, ACL/POSIX permissions, atomic rename,
  and recursive deletion helpers (macOS, Linux, and Windows parity)."
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [cordis.windows-acl :as win-acl])
  (:import [java.io File]
           [java.nio ByteBuffer]
           [java.nio.channels FileChannel]
           [java.nio.charset StandardCharsets]
           [java.nio.file AccessDeniedException AtomicMoveNotSupportedException CopyOption
                          DirectoryStream FileAlreadyExistsException FileSystemException
                          Files LinkOption NoSuchFileException OpenOption Path
                          StandardCopyOption StandardOpenOption]
           [java.nio.file.attribute AclEntry AclEntryFlag AclEntryPermission AclEntryType
                                    AclFileAttributeView BasicFileAttributes
                                    DosFileAttributeView FileAttribute PosixFilePermissions
                                    UserPrincipal]
           [java.security MessageDigest]
           [java.util EnumSet HexFormat Iterator]
           [java.util.regex Pattern]))

(def ^:private ^"[Ljava.nio.file.LinkOption;" no-links
  (into-array LinkOption [LinkOption/NOFOLLOW_LINKS]))

(def ^:private ^"[Ljava.nio.file.LinkOption;" follow-links
  (make-array LinkOption 0))

(def ^:private ^"[Ljava.nio.file.CopyOption;" atomic-move-opts
  (into-array CopyOption [StandardCopyOption/ATOMIC_MOVE
                          StandardCopyOption/REPLACE_EXISTING]))

(def ^:private ^"[Ljava.nio.file.CopyOption;" replace-move-opts
  (into-array CopyOption [StandardCopyOption/REPLACE_EXISTING]))

(def ^:private ^"[Ljava.nio.file.OpenOption;" write-trunc-nofollow-opts
  (into-array OpenOption [StandardOpenOption/WRITE
                          StandardOpenOption/TRUNCATE_EXISTING
                          LinkOption/NOFOLLOW_LINKS]))

(def ^:private ^"[Ljava.nio.file.OpenOption;" lock-open-opts
  (into-array OpenOption [StandardOpenOption/WRITE
                          LinkOption/NOFOLLOW_LINKS]))

(def ^:private default-path-sep-pattern
  (re-pattern (Pattern/quote File/pathSeparator)))

(def ^:private ^"[Ljava.lang.Object;" lock-stripes
  (into-array Object (repeatedly 64 #(Object.))))

(defn windows-os?
  "Return true when running on (or given an `os.name` string for) Windows."
  ([] (win-acl/windows-os?))
  ([os-name] (win-acl/windows-os? os-name)))

(defn windows-abs-path?
  "Return true if `s` is an absolute Windows drive path (`C:\\...` or `C:/...`) or UNC path."
  [s]
  (boolean (and (string? s)
                (or (re-find #"^[A-Za-z]:[/\\]" s)
                    (str/starts-with? s "\\\\")
                    (str/starts-with? s "//")))))

(defn abs-dir-str?
  "Return true if `s` is a non-blank absolute directory path string for the target OS."
  [s win?]
  (and (string? s)
       (not (str/blank? s))
       (if win?
         (or (windows-abs-path? s) (.isAbsolute (io/file s)))
         (.isAbsolute (io/file s)))))

(defn as-path
  "Coerce a `Path`, `File`, or path `String` to a `java.nio.file.Path`."
  ^Path [p]
  (cond
    (instance? Path p) ^Path p
    (instance? File p) (.toPath ^File p)
    (string? p) (.toPath ^File (io/file p))
    :else (throw (ex-info "Expected path as String, File, or Path" {:reason :bad-request :value p}))))

(defn resolve-with-real-ancestor
  "Resolve the deepest existing ancestor of `path` via `toRealPath` (following
  links) and re-attach remaining nonexistent segments normalized. When
  `preserve-leaf?` is true, resolves the parent directory before collapsing `..`
  while keeping the leaf filename unresolved (for NOFOLLOW_LINKS checks)."
  (^Path [^Path path] (resolve-with-real-ancestor path false))
  (^Path [^Path path preserve-leaf?]
   (let [^Path abs (.toAbsolutePath path)
         ^Path leaf (when preserve-leaf? (.getFileName abs))
         leaf-str (when leaf (str leaf))
         separate-leaf? (and preserve-leaf?
                             (some? leaf)
                             (some? (.getParent abs))
                             (not= "." leaf-str)
                             (not= ".." leaf-str))]
     (if separate-leaf?
       (.resolve (resolve-with-real-ancestor (.getParent abs) false) leaf)
       (loop [^Path cur abs
              tail ()]
         (if (nil? cur)
           (.normalize abs)
           (let [^Path resolved (when (Files/exists cur follow-links)
                                  (try (.toRealPath cur follow-links)
                                       (catch NoSuchFileException _ nil)))]
             (if resolved
               (let [^Path joined (reduce (fn [^Path acc ^Path seg] (.resolve acc seg))
                                          resolved tail)]
                 (.normalize joined))
               (let [^Path seg (.getFileName cur)]
                 (recur (.getParent cur) (if seg (conj tail seg) tail)))))))))))

(defn path-lock-stripe
  "Return a bounded monitor object for `path` (shared across plugin generations
  in the same JVM without polluting the global String intern table)."
  [^Path path]
  (aget lock-stripes (bit-and (hash (str path)) 63)))

;; ---- Iterative, symlink-safe recursive deletion (chmod 0000 / junction safe) ----

(defn- read-attrs-no-links ^BasicFileAttributes [^Path p]
  (try
    (Files/readAttributes p BasicFileAttributes no-links)
    (catch Exception _ nil)))

(defn- make-deletable! [^Path p ^BasicFileAttributes attrs]
  (let [^BasicFileAttributes a (or attrs (read-attrs-no-links p))]
    (when (and a (not (.isSymbolicLink a)) (not (.isOther a)))
      (let [views (.supportedFileAttributeViews (.getFileSystem p))]
        (when (and (.isDirectory a) (contains? views "posix"))
          (try
            (Files/setPosixFilePermissions p (PosixFilePermissions/fromString "rwx------"))
            (catch Exception _)))
        (when (contains? views "dos")
          (try
            (when-let [^DosFileAttributeView dos (Files/getFileAttributeView p DosFileAttributeView no-links)]
              (.setReadOnly dos false))
            (catch Exception _)))))))

(defn delete-tree-path!
  "Iteratively delete `root` (a `java.nio.file.Path`) in post-order using
  `NOFOLLOW_LINKS`. Symlinks and Windows NTFS junctions (`isOther`) are unlinked
  directly without descending or modifying targets; real directories are made
  writable/traversable before listing so chmod 0000 trees delete cleanly."
  [^Path root]
  (when root
    (loop [stack [[:enter root]]]
      (when-let [entry (peek stack)]
        (let [phase (nth entry 0)
              ^Path p (nth entry 1)
              rest-stack (pop stack)]
          (if (= :exit phase)
            (do
              (try (Files/deleteIfExists p) (catch Exception _))
              (recur rest-stack))
            (let [^BasicFileAttributes attrs (read-attrs-no-links p)]
              (cond
                (nil? attrs)
                (recur rest-stack)

                (or (.isSymbolicLink attrs) (.isOther attrs))
                (do
                  (try (Files/deleteIfExists p) (catch Exception _))
                  (recur rest-stack))

                (.isDirectory attrs)
                (do
                  (make-deletable! p attrs)
                  (let [children (try
                                   (with-open [^DirectoryStream ds (Files/newDirectoryStream p)]
                                     (let [^Iterator it (.iterator ds)]
                                       (loop [acc []]
                                         (if (.hasNext it)
                                           (recur (conj acc ^Path (.next it)))
                                           acc))))
                                   (catch Exception _ []))]
                    (recur (into (conj rest-stack [:exit p])
                                 (map (fn [^Path child] [:enter child]))
                                 children))))

                :else
                (do
                  (make-deletable! p attrs)
                  (try (Files/deleteIfExists p) (catch Exception _))
                  (recur rest-stack))))))))))

(defn delete-tree-quietly!
  "Best-effort recursive deletion of `root` (`Path`, `File`, or path `String`).
  Swallows exceptions and returns `nil`."
  [root]
  (when root
    (try
      (when (or (instance? Path root) (instance? File root) (string? root))
        (delete-tree-path! (as-path root)))
      (catch Exception _ nil)))
  nil)

;; ---- Transient Windows rename / atomic move helpers ----

(defn transient-windows-move-error?
  "Return true when `e` is a transient filesystem/sharing error (excluding
  `NoSuchFileException`) that can occur during atomic renames on Windows."
  [e]
  (and (or (instance? AccessDeniedException e)
           (instance? FileSystemException e))
       (not (instance? NoSuchFileException e))))

(defn- sleep-backoff! [^long ms]
  (try
    (Thread/sleep ms)
    (catch InterruptedException ie
      (.interrupt (Thread/currentThread))
      (throw ie))))

(defn move-with-retry!
  "Move `tmp` to `target` using `ATOMIC_MOVE` + `REPLACE_EXISTING` (falling back
  to `REPLACE_EXISTING` if atomic move is unsupported), retrying transient
  `FileSystemException` / `AccessDeniedException` failures with short backoff.
  Options:
  - `:max-attempts` (default 6)
  - `:windows-only?` (default false) — when true, only retries transient errors on Windows."
  ([^Path tmp ^Path target] (move-with-retry! tmp target {}))
  ([^Path tmp ^Path target {:keys [max-attempts windows-only?]
                            :or {max-attempts 6 windows-only? false}}]
   (loop [attempt 0 atomic? true]
     (let [outcome (try
                     (Files/move tmp target (if atomic? atomic-move-opts replace-move-opts))
                     ::ok
                     (catch AtomicMoveNotSupportedException _ ::fallback)
                     (catch FileSystemException e
                       (if (and (or (not windows-only?) (windows-os?))
                                (< attempt max-attempts)
                                (transient-windows-move-error? e))
                         ::retry
                         (throw e))))]
       (case outcome
         ::ok nil
         ::fallback (recur attempt false)
         ::retry (do (sleep-backoff! (long (min 320 (* 10 (bit-shift-left 1 attempt)))))
                     (recur (inc attempt) atomic?)))))))

(defn retry-transient-io
  "Invoke zero-arg `f`, retrying transient Windows `FileSystemException`s up to
  `max-attempts` times with short linear backoff."
  ([f] (retry-transient-io 5 f))
  ([max-attempts f]
   (loop [attempt 0]
     (let [[status val] (try
                          [::ok (f)]
                          (catch FileSystemException e
                            (if (and (< attempt max-attempts) (transient-windows-move-error? e))
                              [::retry nil]
                              (throw e))))]
       (if (= ::retry status)
         (do (sleep-backoff! (long (* 10 (inc attempt))))
             (recur (inc attempt)))
         val)))))

;; ---- Owner-only POSIX / Windows ACL helpers ----

(defn current-principal
  "Resolve the `UserPrincipal` for the current JVM user on `path`'s filesystem
  (trying `USERDOMAIN\\user` before bare `user` on Windows ACL filesystems)."
  [^Path path]
  (let [fs (.getFileSystem path)
        svc (.getUserPrincipalLookupService fs)
        user-name (System/getProperty "user.name")
        domain (when (contains? (.supportedFileAttributeViews fs) "acl")
                 (not-empty (System/getenv "USERDOMAIN")))
        candidates (cond-> []
                     (and domain user-name) (conj (str domain "\\" user-name))
                     user-name (conj user-name))]
    (or (some (fn [candidate]
                (try (.lookupPrincipalByName svc candidate)
                     (catch Exception _ nil)))
              candidates)
        (throw (ex-info "Cannot resolve current user principal" {:user user-name :domain domain})))))

(defn owner-acl-entry
  "Build an ALLOW `AclEntry` granting all permissions to `principal`, optionally
  with `FILE_INHERIT` and `DIRECTORY_INHERIT` flags."
  ^AclEntry [^UserPrincipal principal inherit?]
  (let [builder (doto (AclEntry/newBuilder)
                  (.setType AclEntryType/ALLOW)
                  (.setPrincipal principal)
                  (.setPermissions (EnumSet/allOf AclEntryPermission)))]
    (when inherit?
      (.setFlags builder (EnumSet/of AclEntryFlag/FILE_INHERIT AclEntryFlag/DIRECTORY_INHERIT)))
    (.build builder)))

(defn private-mode-attrs
  "Build an NIO `FileAttribute[]` for owner-only permissions (`mode` e.g.
  `\"rwx------\"` or `\"rw-------\"`) on POSIX or Windows ACL filesystems.
  When `:require-acl?` is true, throws `:forbidden` if the filesystem supports
  neither POSIX nor ACL views; otherwise returns an empty `FileAttribute[]`."
  ([^Path path mode]
   (private-mode-attrs path mode {}))
  ([^Path path mode {:keys [require-acl?] :or {require-acl? false}}]
   (let [views (.supportedFileAttributeViews (.getFileSystem path))]
     (into-array FileAttribute
       (cond
         (contains? views "posix")
         [(PosixFilePermissions/asFileAttribute (PosixFilePermissions/fromString mode))]

         (contains? views "acl")
         [(let [acl [(owner-acl-entry (current-principal path) (= mode "rwx------"))]]
            (reify FileAttribute (name [_] "acl:acl") (value [_] acl)))]

         require-acl?
         (throw (ex-info "Private paths require a filesystem with access controls" {:reason :forbidden}))

         :else [])))))

(defn private-file-mode
  "Strict `private-mode-attrs` requiring POSIX or Windows ACL support."
  [^Path path mode]
  (private-mode-attrs path mode {:require-acl? true}))

(defn apply-private-acl!
  "Apply an explicit owner-only Windows ACL to `path` (no-op on POSIX filesystems).
  Sets `FILE_INHERIT`/`DIRECTORY_INHERIT` for directories or `\"rwx------\"`."
  [^Path path mode]
  (let [views (.supportedFileAttributeViews (.getFileSystem path))]
    (when (and (contains? views "acl") (not (contains? views "posix")))
      (when-let [^AclFileAttributeView view (Files/getFileAttributeView path AclFileAttributeView no-links)]
        (.setAcl view [(owner-acl-entry (current-principal path)
                                        (or (= mode "rwx------") (Files/isDirectory path no-links)))])))))

(defn apply-private-file-mode!
  "Best-effort tighten an existing file to owner-only permissions (`mode` defaults
  to `\"rw-------\"`) on POSIX or Windows ACL filesystems."
  ([^Path path]
   (apply-private-file-mode! path "rw-------"))
  ([^Path path mode]
   (let [views (.supportedFileAttributeViews (.getFileSystem path))]
     (cond
       (contains? views "posix")
       (try (Files/setPosixFilePermissions path (PosixFilePermissions/fromString mode))
            (catch Exception _))
       (contains? views "acl")
       (try (apply-private-acl! path mode)
            (catch Exception _))))))

(defn owned-by-current-user?
  "Return true iff `path` (not following links) is owned by the current user
  (or Windows Administrators with an explicit ALLOW ACE for the current user)."
  ([^Path path]
   (owned-by-current-user? path (current-principal path)))
  ([^Path path cur]
   (let [fs (.getFileSystem path)
         owner (Files/getOwner path no-links)
         views (.supportedFileAttributeViews fs)]
     (cond
       (= owner cur) true
       (contains? views "acl")
       (let [entries (try (vec (.getAcl ^AclFileAttributeView (Files/getFileAttributeView path AclFileAttributeView no-links)))
                          (catch Exception _ []))]
         (win-acl/acl-owner-matches? owner cur entries))
       :else false))))

(defn private-access?
  "Return true iff `path` (not following links) is accessible only to the current
  user (and SYSTEM/Administrators on Windows NTFS)."
  ([^Path path]
   (private-access? path (current-principal path)))
  ([^Path path cur]
   (let [fs (.getFileSystem path)
         owner (Files/getOwner path no-links)
         views (.supportedFileAttributeViews fs)]
     (cond
       (contains? views "posix")
       (and (= owner cur)
            (str/ends-with? (PosixFilePermissions/toString (Files/getPosixFilePermissions path no-links)) "------"))

       (contains? views "acl")
       (if-let [^AclFileAttributeView view (Files/getFileAttributeView path AclFileAttributeView no-links)]
         (let [entries (vec (.getAcl view))]
           (boolean
             (and (seq entries)
                  (win-acl/acl-owner-matches? owner cur entries)
                  (every? (fn [^AclEntry entry]
                            (or (not= AclEntryType/ALLOW (.type entry))
                                (= owner (.principal entry))
                                (= cur (.principal entry))
                                (win-acl/windows-privileged-principal? (.principal entry))))
                          entries))))
         false)

       :else false))))

(defn symlink-or-junction?
  "Return true if `p` is a symbolic link or (on Windows) an NTFS reparse point / junction."
  [^Path p]
  (or (Files/isSymbolicLink p)
      (when (windows-os?)
        (when-let [^BasicFileAttributes attrs (read-attrs-no-links p)]
          (or (.isSymbolicLink attrs)
              (.isOther attrs))))))

(defn parent-dir-safe?
  "Return true iff `dir` is an existing non-symlink/non-junction directory that
  cannot have entries replaced by other unprivileged users (not group- or
  world-writable on POSIX, and owned by current user / privileged on ACL)."
  [^Path dir]
  (and dir
       (Files/exists dir no-links)
       (Files/isDirectory dir no-links)
       (not (symlink-or-junction? dir))
       (let [views (.supportedFileAttributeViews (.getFileSystem dir))
             cur (current-principal dir)]
         (cond
           (contains? views "posix")
           (let [owner (Files/getOwner dir no-links)
                 perms (Files/getPosixFilePermissions dir no-links)]
             (and (= owner cur)
                  (not (contains? perms java.nio.file.attribute.PosixFilePermission/GROUP_WRITE))
                  (not (contains? perms java.nio.file.attribute.PosixFilePermission/OTHERS_WRITE))))

           (contains? views "acl")
           (private-access? dir cur)

           :else false))))

(defn- posix-sticky-bit? [^Path p]
  (try
    (let [mode (Files/getAttribute p "unix:mode" no-links)]
      (and (number? mode) (not (zero? (bit-and (int mode) 01000)))))
    (catch Exception _ false)))

(defn- posix-root-owner? [^Path p ^UserPrincipal owner]
  (or (= "root" (.getName owner))
      (try
        (let [uid (Files/getAttribute p "unix:uid" no-links)]
          (and (number? uid) (zero? (long uid))))
        (catch Exception _ false))))

(defn- ancestor-dir-safe? [^Path anc cur views]
  (and (Files/exists anc no-links)
       (Files/isDirectory anc no-links)
       (not (symlink-or-junction? anc))
       (cond
         (contains? views "posix")
         (let [owner (Files/getOwner anc no-links)
               perms (Files/getPosixFilePermissions anc no-links)
               other-write? (or (contains? perms java.nio.file.attribute.PosixFilePermission/GROUP_WRITE)
                                (contains? perms java.nio.file.attribute.PosixFilePermission/OTHERS_WRITE))]
           (and (or (= owner cur) (posix-root-owner? anc owner))
                (or (not other-write?) (posix-sticky-bit? anc))))

         (contains? views "acl")
         (if-let [^AclFileAttributeView view (Files/getFileAttributeView anc AclFileAttributeView no-links)]
           (let [owner (Files/getOwner anc no-links)
                 entries (vec (.getAcl view))]
             (boolean
               (and (or (= owner cur)
                        (win-acl/windows-privileged-principal? owner)
                        (win-acl/acl-owner-matches? owner cur entries))
                    (every? (fn [^AclEntry entry]
                              (or (not= AclEntryType/ALLOW (.type entry))
                                  (= owner (.principal entry))
                                  (= cur (.principal entry))
                                  (win-acl/windows-privileged-principal? (.principal entry))
                                  (not-any? #{AclEntryPermission/DELETE
                                              AclEntryPermission/DELETE_CHILD
                                              AclEntryPermission/WRITE_ACL
                                              AclEntryPermission/WRITE_OWNER}
                                            (.permissions entry))))
                            entries))))
           false)

         :else false)))

(defn- ancestor-chain-safe?
  "Return true iff `dir` and every ancestor up to the filesystem root satisfy
  `ancestor-dir-safe?`."
  [^Path dir]
  (and dir
       (let [^Path abs (.toAbsolutePath dir)
             views (.supportedFileAttributeViews (.getFileSystem abs))
             cur (current-principal abs)]
         (loop [^Path anc abs]
           (if (nil? anc)
             true
             (if (ancestor-dir-safe? anc cur views)
               (recur (.getParent anc))
               false))))))

(defn parent-chain-safe?
  "Return true iff `dir` satisfies `parent-dir-safe?` and every ancestor up to
  the filesystem root is a non-symlink/non-junction directory that unprivileged
  other users cannot use to rename or replace `dir`."
  [^Path dir]
  (and (parent-dir-safe? dir)
       (let [^Path parent (.getParent (.toAbsolutePath dir))]
         (or (nil? parent) (ancestor-chain-safe? parent)))))

(defn private-directory!
  "Ensure `dir` exists as a non-symlink/non-junction directory owned by and
  accessible only to the current user. When `upgrade-managed?` is true, tightens
  permissions on an existing user-owned directory."
  ([^Path dir]
   (private-directory! dir false))
  ([^Path dir upgrade-managed?]
   (let [existed? (Files/exists dir no-links)]
     (when (or (symlink-or-junction? dir)
               (and existed? (not (Files/isDirectory dir no-links))))
       (throw (ex-info "Expected a directory owned by the current user" {:reason :forbidden})))
     (let [attrs (private-file-mode dir "rwx------")]
       (when-not existed?
         (Files/createDirectories dir attrs)
         (apply-private-acl! dir "rwx------"))
       (let [cur (current-principal dir)]
         (when-not (and (Files/isDirectory dir no-links)
                        (not (symlink-or-junction? dir))
                        (owned-by-current-user? dir cur))
           (throw (ex-info "Expected a directory owned by the current user" {:reason :forbidden})))
         (when (and upgrade-managed? (not (private-access? dir cur)))
           (let [views (.supportedFileAttributeViews (.getFileSystem dir))]
             (if (and (contains? views "acl") (not (contains? views "posix")))
               (apply-private-acl! dir "rwx------")
               (let [^FileAttribute attr (first attrs)]
                 (Files/setAttribute dir (.name attr) (.value attr) no-links)))))
         (when-not (private-access? dir cur)
           (throw (ex-info "Private directory requires owner-only permissions" {:reason :forbidden}))))))))

;; ---- Shared private file I/O, locking, and platform config-dir helpers ----

(defn ensure-private-parent-dirs!
  "Create missing directory `dir` (and parents) with owner-only permissions."
  [^Path dir]
  (when (and dir (not (Files/exists dir no-links)))
    (Files/createDirectories dir (private-mode-attrs dir "rwx------"))))

(defn write-and-force!
  "Write all bytes of `data` to `path` (not following links) and fsync."
  [^Path path ^bytes data]
  (with-open [ch (FileChannel/open path write-trunc-nofollow-opts)]
    (let [buf (ByteBuffer/wrap data)]
      (while (.hasRemaining buf)
        (.write ch buf)))
    (.force ch true)))

(defn- trusted-symlink-owner? [^Path link cur views]
  (cond
    (contains? views "posix")
    (let [owner (Files/getOwner link no-links)]
      (or (= owner cur) (posix-root-owner? link owner)))

    (contains? views "acl")
    (let [owner (Files/getOwner link no-links)]
      (or (= owner cur)
          (win-acl/windows-privileged-principal? owner)))

    :else false))

(defn- path-segments [^Path p]
  (let [cnt (.getNameCount p)]
    (loop [i (int 0) acc (transient [])]
      (if (< i cnt)
        (recur (unchecked-inc-int i) (conj! acc (.getName p i)))
        (persistent! acc)))))

(defn- walk-verified-path!
  "Walk `start-path` top-down from the filesystem root, verifying every existing
  ancestor and expanding symlink targets hop-by-hop via `Files/readSymbolicLink`
  (bounded to 40 hops, validating every intermediate component without jumping
  via `toRealPath`).
  - When `follow-leaf?` is false, walks `(.getParent (.toAbsolutePath start-path))`.
  - When `follow-leaf?` is true, walks `(.toAbsolutePath start-path)` including
    following symlinks on the final filename component (e.g. a settings leaf
    symlink) and returns the verified canonical parent directory of the final
    non-symlink file (or `:missing` when `create-missing?` is false and a parent
    directory is absent).
  - When `create-missing?` is true, creates missing parent directories directly
    under the verified canonical ancestor with owner-only permissions."
  [^Path start-path {:keys [create-missing? follow-leaf?]}]
  (let [^Path abs-start (.toAbsolutePath start-path)
        ^Path walk-target (if follow-leaf? abs-start (.getParent abs-start))]
    (when-not walk-target
      (throw (ex-info (str "Path has no parent directory: " start-path)
                      {:reason :forbidden :path (str start-path)})))
    (let [^Path root (.getRoot walk-target)
          views (.supportedFileAttributeViews (.getFileSystem walk-target))
          cur-principal (current-principal walk-target)]
      (when-not (and root (ancestor-dir-safe? root cur-principal views))
        (throw (ex-info (str "Refusing operation under unsafe filesystem root: " root)
                        {:reason :forbidden :path (str start-path)})))
      (let [res
            (loop [^Path cur root
                   segs (seq (path-segments walk-target))
                   hops (int 0)
                   first-leaf-link-parent nil]
              (if-not segs
                cur
                (let [^Path seg (first segs)
                      more (next segs)
                      leaf-step? (and follow-leaf? (nil? more))
                      seg-str (str seg)]
                  (cond
                    (= "." seg-str)
                    (recur cur more hops first-leaf-link-parent)

                    (= ".." seg-str)
                    (recur (or (.getParent cur) cur) more hops first-leaf-link-parent)

                    :else
                    (let [^Path next-p (.resolve cur seg)
                          attrs (try
                                  (Files/readAttributes next-p BasicFileAttributes no-links)
                                  (catch NoSuchFileException _ nil))]
                      (cond
                        (nil? attrs)
                        (cond
                          ;; Dangling leaf symlink (target file or target parent dir does not exist):
                          ;; match File.getCanonicalFile / resolve-with-real-ancestor / workspace.clj
                          ;; by resolving beside the verified original link parent (without creating dirs
                          ;; under the dangling target path!).
                          (some? first-leaf-link-parent) first-leaf-link-parent
                          leaf-step? cur
                          create-missing?
                          (do
                            (try
                              (Files/createDirectory next-p (private-mode-attrs next-p "rwx------"))
                              (catch FileAlreadyExistsException _ nil))
                            (when-not (ancestor-dir-safe? next-p cur-principal views)
                              (throw (ex-info (str "Refusing operation in unsafe parent directory: " next-p)
                                              {:reason :forbidden :path (str start-path)})))
                            (recur next-p more hops first-leaf-link-parent))
                          :else :missing)

                        (.isSymbolicLink ^BasicFileAttributes attrs)
                        (do
                          (when (>= hops 40)
                            (throw (ex-info (str "Too many symbolic link hops in path: " start-path)
                                            {:reason :forbidden :path (str start-path)})))
                          (when-not (trusted-symlink-owner? next-p cur-principal views)
                            (throw (ex-info (str "Refusing to traverse untrusted symlink in path: " next-p)
                                            {:reason :forbidden :path (str start-path)})))
                          (let [^Path target (Files/readSymbolicLink next-p)
                                target-segs (path-segments target)
                                next-segs (concat target-segs more)
                                leaf-link-parent (or first-leaf-link-parent (when leaf-step? cur))]
                            (if (.isAbsolute target)
                              (let [^Path t-root (.getRoot target)]
                                (when-not (and t-root (ancestor-dir-safe? t-root cur-principal views))
                                  (throw (ex-info (str "Refusing to traverse symlink to unsafe root: " t-root)
                                                  {:reason :forbidden :path (str start-path)})))
                                (recur t-root (seq next-segs) (unchecked-inc-int hops) leaf-link-parent))
                              (recur cur (seq next-segs) (unchecked-inc-int hops) leaf-link-parent))))

                        (and (windows-os?) (.isOther ^BasicFileAttributes attrs))
                        (throw (ex-info (str "Refusing to traverse reparse point / junction in path: " next-p)
                                        {:reason :forbidden :path (str start-path)}))

                        leaf-step?
                        ;; Non-symlink final leaf inside already-verified `cur`: parent directory is `cur`.
                        cur

                        (.isDirectory ^BasicFileAttributes attrs)
                        (do
                          (when-not (ancestor-dir-safe? next-p cur-principal views)
                            (throw (ex-info (str "Refusing operation in unsafe parent directory chain: " next-p)
                                            {:reason :forbidden :path (str start-path)})))
                          (recur next-p more hops first-leaf-link-parent))

                        :else
                        (throw (ex-info (str "Parent path component is not a directory: " next-p)
                                        {:reason :forbidden :path (str start-path)}))))))))]
        (if (= :missing res)
          :missing
          (do
            (when-not (parent-dir-safe? ^Path res)
              (throw (ex-info (str "Refusing operation in unsafe parent directory: " res)
                              {:reason :forbidden :path (str start-path)})))
            ^Path res))))))

(defn resolve-verified-parent!
  "Walk the parent directory of `path` top-down from the filesystem root,
  verifying every existing ancestor and symlink hop, and creating any missing
  subdirectories directly under the verified canonical ancestor with owner-only
  permissions. Returns the verified canonical parent `Path`."
  ^Path [^Path path]
  ^Path (walk-verified-path! path {:create-missing? true :follow-leaf? false}))

(defn verify-existing-parent-chain!
  "Read-only counterpart to `resolve-verified-parent!`: validates every lexical
  ancestor and symlink hop of `path`'s parent without creating directories.
  Returns the verified canonical parent `Path`, or `:missing` on confirmed
  `NoSuchFileException` (surfacing `AccessDeniedException`/I/O errors and
  throwing `:forbidden` on any unsafe ancestor)."
  [^Path path]
  (walk-verified-path! path {:create-missing? false :follow-leaf? false}))

(defn resolve-verified-file-parent!
  "Walk `file-path` (including any symlink hops on its leaf filename) top-down
  with full intermediate ancestor verification and return the verified canonical
  parent directory of the resolved file (or `:missing` when `create-missing?`
  is false and a parent directory does not exist)."
  [^Path file-path create-missing?]
  (walk-verified-path! file-path {:create-missing? (boolean create-missing?) :follow-leaf? true}))

(defn atomic-write-private!
  "Atomically write `data` to `path` via a private temp file + fsync + retry rename
  inside a verified non-replaceable parent chain. When `:require-acl?` is true,
  fails closed unless owner-only permissions are enforced and verified on the
  temp file before writing."
  ([^Path path ^bytes data ^String prefix ^String suffix]
   (atomic-write-private! path data prefix suffix {}))
  ([^Path path ^bytes data ^String prefix ^String suffix {:keys [require-acl?] :or {require-acl? false}}]
   (let [^Path real-parent (resolve-verified-parent! path)
         ^Path real-path (.resolve real-parent (.getFileName path))
         attrs (private-mode-attrs real-path "rw-------" {:require-acl? require-acl?})
         tmp (Files/createTempFile real-parent prefix suffix attrs)]
     (try
       (apply-private-file-mode! tmp)
       (when (and require-acl? (not (private-access? tmp)))
         (throw (ex-info (str "Could not enforce owner-only permissions on temporary file: " tmp)
                         {:reason :forbidden :path (str real-path)})))
       (write-and-force! tmp data)
       (move-with-retry! tmp real-path {:max-attempts 5})
       (finally
         (Files/deleteIfExists tmp))))))

(defn lock-sibling-path ^Path [^Path file]
  (.resolveSibling file (str (.getFileName file) ".lock")))

(defn- open-private-lock-channel ^FileChannel [^Path lf]
  (loop [attempt 0]
    (when (or (symlink-or-junction? lf)
              (and (Files/exists lf no-links) (not (Files/isRegularFile lf no-links))))
      (throw (ex-info (str "Refusing to lock non-regular or symlink lock file: " lf)
                      {:reason :forbidden :path (str lf)})))
    (when-not (Files/exists lf no-links)
      (try
        (Files/createFile lf (private-mode-attrs lf "rw-------"))
        (catch FileAlreadyExistsException _)))
    (let [^FileChannel ch (try
                            (FileChannel/open lf lock-open-opts)
                            (catch NoSuchFileException e
                              (if (< attempt 3)
                                nil
                                (throw e))))]
      (if ch
        (try
          (when (or (symlink-or-junction? lf) (not (Files/isRegularFile lf no-links)))
            (throw (ex-info (str "Refusing to lock non-regular or symlink lock file: " lf)
                            {:reason :forbidden :path (str lf)})))
          ch
          (catch Throwable t
            (try (.close ch) (catch Throwable _))
            (throw t)))
        (recur (inc attempt))))))

(defn with-locked-file
  "Serialize threads in this JVM via a bounded path lock stripe and coordinate
  across processes with an exclusive `FileChannel.lock()` on `<path>.lock`
  inside a verified non-replaceable parent chain, created with private mode
  attributes and opened with `NOFOLLOW_LINKS` without `CREATE`."
  [^Path path f]
  (let [^Path real-parent (resolve-verified-parent! path)
        ^Path lf (.resolve real-parent (str (.getFileName path) ".lock"))]
    (locking (path-lock-stripe lf)
      (with-open [ch (open-private-lock-channel lf)]
        (with-open [_lock (.lock ch)]
          (f))))))

(defn default-config-dir-parts
  "Authoritative Cordis config directory components `[base & subdirs]` matching
  across `cordis.workspace`, `plugins/settings`, and `plugins/secrets`."
  [{:keys [os-name xdg-config-home appdata local-appdata user-home]}]
  (let [win? (windows-os? (or os-name (System/getProperty "os.name")))
        xdg (not-empty (some-> xdg-config-home str str/trim))
        appd (not-empty (some-> appdata str str/trim))
        lappd (not-empty (some-> local-appdata str str/trim))
        home (not-empty (some-> user-home str str/trim))]
    (cond
      (abs-dir-str? xdg win?) [xdg "cordis"]
      win? (let [base (cond
                        (abs-dir-str? appd true) appd
                        (abs-dir-str? lappd true) lappd
                        :else nil)]
             (if base
               [base "Cordis"]
               (when home [home "AppData" "Roaming" "Cordis"])))
      home [home ".config" "cordis"]
      :else nil)))

(defn default-windows-local-base-parts
  "Windows LocalAppData base components `[base & subdirs]` (preferring absolute
  `LOCALAPPDATA`, falling back to `APPDATA` when `allow-roaming-fallback?` is
  true, else `<user-home>/AppData/Local`)."
  [{:keys [local-appdata appdata user-home allow-roaming-fallback?]}]
  (let [lappd (not-empty (some-> local-appdata str str/trim))
        appd (not-empty (some-> appdata str str/trim))
        home (not-empty (some-> user-home str str/trim))]
    (cond
      (abs-dir-str? lappd true) [lappd]
      (and allow-roaming-fallback? (abs-dir-str? appd true)) [appd]
      home [home "AppData" "Local"]
      :else nil)))

(defn default-data-dir-parts
  "Authoritative Cordis user data directory components `[base & subdirs]`
  (preferring absolute `XDG_DATA_HOME`, Windows `LOCALAPPDATA`/`APPDATA`, or
  `<user-home>/.local/share/cordis`)."
  [{:keys [os-name xdg-data-home local-appdata appdata user-home]}]
  (let [win? (windows-os? (or os-name (System/getProperty "os.name")))
        xdg (not-empty (some-> xdg-data-home str str/trim))
        home (not-empty (some-> user-home str str/trim))]
    (cond
      (abs-dir-str? xdg win?) [xdg "cordis"]
      win? (when-let [base (default-windows-local-base-parts
                             {:local-appdata local-appdata
                              :appdata appdata
                              :user-home home
                              :allow-roaming-fallback? true})]
             (conj base "Cordis"))
      home [home ".local" "share" "cordis"]
      :else nil)))

;; ---- Hashing & PATH lookup ----

(defn sha256-hex
  "Compute lowercase hex SHA-256 digest of a UTF-8 string (or byte array)."
  ^String [input]
  (let [^bytes bs (if (bytes? input)
                    input
                    (let [^String s (or input "")]
                      (.getBytes s StandardCharsets/UTF_8)))
        digest (.digest (MessageDigest/getInstance "SHA-256") bs)]
    (.formatHex (HexFormat/of) digest)))

(defn find-on-path
  "Search `path-env` (defaults to `(System/getenv \"PATH\")`) for the first
  existing regular file matching any candidate filename in `names`. Returns its
  absolute path string or `nil`."
  ([names] (find-on-path (System/getenv "PATH") names))
  ([path-env names]
   (when (and (string? path-env) (not (str/blank? path-env)))
     (let [dirs (str/split path-env default-path-sep-pattern)]
       (some (fn [candidate]
               (some (fn [raw-d]
                       (let [d (-> raw-d str/trim (str/replace #"^\"|\"$" ""))]
                         (when-not (str/blank? d)
                           (let [f (io/file d candidate)]
                             (when (.isFile f) (.getAbsolutePath f))))))
                     dirs))
             names)))))
