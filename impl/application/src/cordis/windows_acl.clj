(ns ^:no-doc cordis.windows-acl
  "Cached Windows well-known SID resolution (SYSTEM `S-1-5-18` and
  Administrators `S-1-5-32-544`) via JDK 22+ Foreign Function & Memory API
  (`advapi32.dll` `ConvertStringSidToSidW` + `LookupAccountSidW`, freed via
  `kernel32.dll` `LocalFree`) for localized Windows NTFS ACL verification.

  Never calls `UserPrincipalLookupService.lookupPrincipalByName` with SID
  strings: OpenJDK forwards those to Win32 `LookupAccountNameW`, which rejects
  SID strings with `ERROR_NONE_MAPPED` and triggers uncached LSA/Domain
  Controller RPCs."
  (:require [clojure.string :as str])
  (:import [java.lang.foreign Arena FunctionDescriptor Linker Linker$Option
                              MemoryLayout MemoryLayout$PathElement
                              MemorySegment SymbolLookup ValueLayout ValueLayout$OfInt]
           [java.lang.invoke MethodHandle]
           [java.nio ByteOrder]
           [java.nio.charset StandardCharsets]
           [java.nio.file.attribute AclEntry AclEntryType]
           [java.util Locale]))

(defn windows-os?
  "Return true when running on (or given an `os.name` string for) Windows."
  ([] (windows-os? (System/getProperty "os.name")))
  ([os-name]
   (and (string? os-name)
        (str/starts-with? (.toLowerCase ^String os-name Locale/ROOT) "windows"))))

(def ^:private windows?
  (windows-os?))

(def ^:private system-sid "S-1-5-18")
(def ^:private admin-sid "S-1-5-32-544")
(def ^:private error-insufficient-buffer 122)

(def ^:private ^ValueLayout$OfInt dword-le
  (.withOrder ValueLayout/JAVA_INT_UNALIGNED ByteOrder/LITTLE_ENDIAN))

(def ^:private windows-admin-principal-pattern
  #"(?i)^(?:BUILTIN\\Administrators|S-1-5-32-544)$")

(def ^:private windows-privileged-principal-pattern
  #"(?i)^(?:NT AUTHORITY\\SYSTEM|BUILTIN\\Administrators|S-1-5-18|S-1-5-32-544)$")

(defn normalize-principal-name
  "Normalize a Windows principal name for case-insensitive matching using
  `Locale/ROOT`."
  [s]
  (when (string? s)
    (.toLowerCase ^String s Locale/ROOT)))

(defn- invoke-native [handle args]
  (if (instance? MethodHandle handle)
    (.invokeWithArguments ^MethodHandle handle ^java.util.List args)
    (apply handle args)))

(defn- read-utf16le-wchars [^MemorySegment seg ^long wchar-count]
  (if (<= wchar-count 0)
    ""
    (let [byte-len (min (.byteSize seg) (* 2 wchar-count))
          bs (.toArray (.asSlice seg 0 byte-len) ValueLayout/JAVA_BYTE)
          s (String. bs StandardCharsets/UTF_16LE)
          nul-idx (.indexOf s 0)]
      (if (>= nul-idx 0)
        (.substring s 0 nul-idx)
        s))))

(def ^:private win32-sid-api
  (delay
    (when windows?
      (try
        (let [linker (Linker/nativeLinker)
              arena (Arena/global)
              adv32 (SymbolLookup/libraryLookup "advapi32.dll" arena)
              k32 (SymbolLookup/libraryLookup "kernel32.dll" arena)
              no-opts (make-array Linker$Option 0)
              capture-layout (Linker$Option/captureStateLayout)
              capture-opts (into-array Linker$Option
                                       [(Linker$Option/captureCallState
                                          (into-array String ["GetLastError"]))])
              err-offset (.byteOffset capture-layout
                                      (into-array MemoryLayout$PathElement
                                                  [(MemoryLayout$PathElement/groupElement "GetLastError")]))
              A ValueLayout/ADDRESS
              I ValueLayout/JAVA_INT
              bind (fn [^SymbolLookup lib ^String sym ret arg-layouts opts]
                     (let [addr (.orElseThrow (.find lib sym))
                           desc (FunctionDescriptor/of ret (into-array MemoryLayout arg-layouts))]
                       (.downcallHandle linker addr desc opts)))]
          {:ConvertStringSidToSidW (bind adv32 "ConvertStringSidToSidW" I [A A] no-opts)
           :LookupAccountSidW (bind adv32 "LookupAccountSidW" I [A A A A A A A] capture-opts)
           :LocalFree (bind k32 "LocalFree" A [A] no-opts)
           :capture-layout capture-layout
           :last-error-offset err-offset})
        (catch Exception e
          (binding [*out* *err*]
            (println "Warning: Win32 FFM SID lookup unavailable; falling back to SID/English principal matching:"
                     (or (.getMessage e) (.getSimpleName (class e)))))
          nil)
        (catch LinkageError e
          (binding [*out* *err*]
            (println "Warning: Win32 FFM SID lookup unavailable; falling back to SID/English principal matching:"
                     (or (.getMessage e) (.getSimpleName (class e)))))
          nil)))))

(defn resolve-sid-account-name-with-api
  "Resolve `sid-str` (e.g. `\"S-1-5-32-544\"`) into `\"DOMAIN\\Name\"` (or
  `\"Name\"` if domain is empty) using the supplied Win32 FFM handle map `api`.
  Returns `nil` on failure and always frees any SID returned by
  `ConvertStringSidToSidW` via `LocalFree`."
  [api ^String sid-str]
  (when (and api (string? sid-str) (not (str/blank? sid-str)))
    (try
      (with-open [arena (Arena/ofConfined)]
        (let [^MemorySegment sid-wstr (.allocateFrom arena sid-str StandardCharsets/UTF_16LE)
              ^MemorySegment sid-out (.allocate arena ValueLayout/ADDRESS)
              ok-sid (int (invoke-native (:ConvertStringSidToSidW api) [sid-wstr sid-out]))]
          (when-not (zero? ok-sid)
            (let [^MemorySegment p-sid (.get sid-out ValueLayout/ADDRESS 0)]
              (when (and (some? p-sid) (not (zero? (.address p-sid))))
                (try
                  (let [^MemoryLayout cap-layout (:capture-layout api)
                        ^long err-offset (:last-error-offset api)
                        ^MemorySegment state-seg (.allocate arena cap-layout)
                        ^MemorySegment cch-name (.allocate arena dword-le)
                        ^MemorySegment cch-dom (.allocate arena dword-le)
                        ^MemorySegment sid-use (.allocate arena dword-le)
                        _ (.set cch-name dword-le 0 (int 0))
                        _ (.set cch-dom dword-le 0 (int 0))
                        ok1 (int (invoke-native (:LookupAccountSidW api)
                                                [state-seg
                                                 MemorySegment/NULL
                                                 p-sid
                                                 MemorySegment/NULL
                                                 cch-name
                                                 MemorySegment/NULL
                                                 cch-dom
                                                 sid-use]))
                        err1 (Integer/toUnsignedLong (.get state-seg dword-le err-offset))]
                    (when (and (zero? ok1) (= err1 error-insufficient-buffer))
                      (let [name-cap (Integer/toUnsignedLong (.get cch-name dword-le 0))
                            dom-cap (Integer/toUnsignedLong (.get cch-dom dword-le 0))]
                        (when (and (pos? name-cap) (<= name-cap 4096) (<= dom-cap 4096))
                          (let [dom-alloc (max 1 dom-cap)
                                ^MemorySegment name-buf (.allocate arena (* 2 name-cap) 2)
                                ^MemorySegment dom-buf (.allocate arena (* 2 dom-alloc) 2)
                                _ (.set cch-name dword-le 0 (int name-cap))
                                _ (.set cch-dom dword-le 0 (int dom-alloc))
                                ok2 (int (invoke-native (:LookupAccountSidW api)
                                                        [state-seg
                                                         MemorySegment/NULL
                                                         p-sid
                                                         name-buf
                                                         cch-name
                                                         dom-buf
                                                         cch-dom
                                                         sid-use]))]
                            (when-not (zero? ok2)
                              (let [name-len (Integer/toUnsignedLong (.get cch-name dword-le 0))
                                    dom-len (Integer/toUnsignedLong (.get cch-dom dword-le 0))
                                    acct (read-utf16le-wchars name-buf name-len)
                                    dom (read-utf16le-wchars dom-buf dom-len)]
                                (when-not (str/blank? acct)
                                  (if (str/blank? dom)
                                    acct
                                    (str dom "\\" acct))))))))))
                  (finally
                    (try
                      (invoke-native (:LocalFree api) [p-sid])
                      (catch Throwable _)))))))))
      (catch Throwable _ nil))))

(defn resolve-sid-account-name
  "Resolve `sid-str` on Windows via `advapi32.dll` `ConvertStringSidToSidW` +
  `LookupAccountSidW` + `kernel32.dll` `LocalFree`. Returns `nil` on
  non-Windows hosts or when native FFM access is unavailable."
  [^String sid-str]
  (when windows?
    (resolve-sid-account-name-with-api @win32-sid-api sid-str)))

(def ^:private cached-admin-principals
  (delay
    (if-let [resolved (normalize-principal-name (resolve-sid-account-name admin-sid))]
      #{resolved}
      #{})))

(def ^:private cached-privileged-principals
  (delay
    (into @cached-admin-principals
          (keep (comp normalize-principal-name resolve-sid-account-name))
          [system-sid])))

(defn resolved-admin-principals
  "Return the cached set of lowercased `\"domain\\name\"` strings resolved once
  per JVM for Windows Administrators (`S-1-5-32-544`), or `#{}` on non-Windows
  or when FFM native access is unavailable."
  []
  @cached-admin-principals)

(defn resolved-privileged-principals
  "Return the cached set of lowercased `\"domain\\name\"` strings resolved once
  per JVM for Windows SYSTEM (`S-1-5-18`) and Administrators (`S-1-5-32-544`),
  or `#{}` on non-Windows or when FFM native access is unavailable."
  []
  @cached-privileged-principals)

(defn- normalize-resolved-set [names]
  (into #{} (keep normalize-principal-name) names))

(defn- principal-name ^String [^java.security.Principal principal]
  (when principal
    (.getName principal)))

(defn- matches-principal? [principal resolved-set pattern]
  (let [pname (principal-name principal)
        norm (normalize-principal-name pname)]
    (boolean
      (and (string? pname)
           (or (contains? resolved-set norm)
               (re-matches pattern pname))))))

(defn windows-admin-principal?
  "Return `true` iff `principal` represents Windows Administrators
  (`S-1-5-32-544`), matching either the cached Win32 FFM resolved account name
  (or explicitly supplied `resolved-admin-names` set for testing) or the
  English/SID fallback pattern."
  ([principal]
   (matches-principal? principal @cached-admin-principals windows-admin-principal-pattern))
  ([principal resolved-admin-names]
   (matches-principal? principal (normalize-resolved-set resolved-admin-names) windows-admin-principal-pattern)))

(defn windows-privileged-principal?
  "Return `true` iff `principal` represents Windows SYSTEM (`S-1-5-18`) or
  Administrators (`S-1-5-32-544`), matching either the cached Win32 FFM
  resolved account names (or explicitly supplied `resolved-privileged-names`
  set for testing) or the English/SID fallback pattern."
  ([principal]
   (matches-principal? principal @cached-privileged-principals windows-privileged-principal-pattern))
  ([principal resolved-privileged-names]
   (matches-principal? principal (normalize-resolved-set resolved-privileged-names) windows-privileged-principal-pattern)))

(defn acl-owner-matches?
  "Return `true` iff `owner` equals `cur`, or `owner` is Windows Administrators
  (matched via `windows-admin-principal?`) AND `entries` contains an explicit
  `ALLOW` ACE for `cur`."
  ([owner cur entries]
   (acl-owner-matches? owner cur entries nil))
  ([owner cur entries resolved-admin-names]
   (or (= owner cur)
       (and (if (some? resolved-admin-names)
              (windows-admin-principal? owner resolved-admin-names)
              (windows-admin-principal? owner))
            (boolean (some (fn [^AclEntry e]
                             (and (= AclEntryType/ALLOW (.type e))
                                  (= cur (.principal e))))
                           entries))))))
