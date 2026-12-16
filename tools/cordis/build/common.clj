(ns cordis.build.common
  "Shared command-line and filesystem operations for offline tools."
  (:require [clojure.java.io :as io]
            [clojure.string :as str])
  (:import [java.lang ProcessBuilder$Redirect]
           [java.io File]
           [java.nio.file DirectoryStream Files LinkOption Path]
           [java.nio.file.attribute BasicFileAttributes DosFileAttributeView FileAttribute PosixFilePermissions]
           [java.util Iterator]
           [java.util.concurrent TimeUnit]))

(def ^:private ^"[Ljava.nio.file.LinkOption;" no-links
  (into-array LinkOption [LinkOption/NOFOLLOW_LINKS]))

(def root (.getCanonicalFile (io/file ".")))
(def proofs (io/file root "proofs"))
(def project (io/file root "impl/core"))

(defn resolve-file [base path]
  (let [file (io/file path)]
    (.getCanonicalFile (if (.isAbsolute file) file (io/file base path)))))

(defn require! [condition message]
  (when-not condition (throw (ex-info message {}))))

(defn cli [usage valid? args f]
  (let [[options operands] (split-with #(not= "--" %) args)
        arguments (vec (concat options (next operands)))]
    (cond
      (some #{"-h" "--help"} options) (println usage)
      (valid? options arguments) (f arguments)
      :else (do (binding [*out* *err*] (println usage)) (System/exit 2)))))

(defn positional? [options]
  (not-any? #(and (str/starts-with? % "-") (not= "-" %)) options))

(defn- make-deletable! [^Path path ^BasicFileAttributes attrs]
  (when (and attrs (not (.isSymbolicLink attrs)) (not (.isOther attrs)))
    (let [views (.supportedFileAttributeViews (.getFileSystem path))]
      (when (and (.isDirectory attrs) (contains? views "posix"))
        (try (Files/setPosixFilePermissions path (PosixFilePermissions/fromString "rwx------"))
             (catch Exception _)))
      (when (contains? views "dos")
        (try (when-let [^DosFileAttributeView dos (Files/getFileAttributeView path DosFileAttributeView no-links)]
               (.setReadOnly dos false))
             (catch Exception _))))))

(defn- delete-work-dir! [^Path root-path]
  (let [first-err (volatile! nil)
        record-err! (fn [^Throwable t]
                      (if-let [^Throwable prev @first-err]
                        (.addSuppressed prev t)
                        (vreset! first-err t)))
        delete-quiet! (fn [^Path p]
                        (try (Files/deleteIfExists p)
                             (catch Throwable t (record-err! t))))]
    (loop [stack [[:enter root-path]]]
      (when-let [entry (peek stack)]
        (let [phase (nth entry 0)
              ^Path p (nth entry 1)
              rest-stack (pop stack)]
          (if (= :exit phase)
            (do (delete-quiet! p)
                (recur rest-stack))
            (let [^BasicFileAttributes attrs
                  (try (Files/readAttributes p BasicFileAttributes no-links)
                       (catch java.nio.file.NoSuchFileException _ nil)
                       (catch Throwable t (record-err! t) nil))]
              (cond
                (nil? attrs)
                (recur rest-stack)

                (or (.isSymbolicLink attrs) (.isOther attrs))
                (do (delete-quiet! p)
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
                                   (catch Throwable t
                                     (record-err! t)
                                     []))]
                    (recur (into (conj rest-stack [:exit p])
                                 (map (fn [^Path child] [:enter child]))
                                 children))))

                :else
                (do (make-deletable! p attrs)
                    (delete-quiet! p)
                    (recur rest-stack))))))))
    (when-let [^Throwable err @first-err]
      (throw err))))

(def ^:private ^:dynamic *surviving-children* nil)

(defn with-work-dir [prefix f]
  (let [dir (.toFile (Files/createTempDirectory prefix (make-array FileAttribute 0)))
        primary-err (volatile! nil)
        surviving (atom [])]
    (try
      (binding [*surviving-children* surviving]
        (f (.getCanonicalFile dir)))
      (catch Throwable t
        (vreset! primary-err t)
        (throw t))
      (finally
        (let [still-alive (filterv #(.isAlive ^Process %) @surviving)]
          (if (seq still-alive)
            (let [pids (mapv #(.pid ^Process %) still-alive)
                  msg (str "Retained work directory " dir
                           " because forcibly destroyed child process(es) are still alive: " pids)
                  retain-err (ex-info msg {:dir (str dir) :pids pids})]
              (binding [*out* *err*]
                (println (str "Warning: " msg)))
              (try
                (let [^"[Ljava.util.concurrent.CompletableFuture;" exit-futs
                      (into-array java.util.concurrent.CompletableFuture
                                  (map #(.onExit ^Process %) still-alive))]
                  (.whenComplete
                    (java.util.concurrent.CompletableFuture/allOf exit-futs)
                    (reify java.util.function.BiConsumer
                      (accept [_ _ exit-err]
                        (when exit-err
                          (binding [*out* *err*]
                            (println (str "Warning: surviving child exit future failed for " dir ": "
                                          (or (ex-message ^Throwable exit-err)
                                              (.getSimpleName (class exit-err)))))))
                        (if (some #(try (.isAlive ^Process %) (catch Throwable _ true)) still-alive)
                          (binding [*out* *err*]
                            (println (str "Warning: retaining work directory " dir
                                          " because surviving child process(es) remain alive")))
                          (try
                            (delete-work-dir! (.toPath dir))
                            (catch Throwable deferred-err
                              (binding [*out* *err*]
                                (println (str "Warning: deferred cleanup of work directory " dir
                                              " failed after child exit: "
                                              (or (ex-message deferred-err)
                                                  (.getSimpleName (class deferred-err)))))))))))))
                (catch Throwable on-exit-err
                  (.addSuppressed ^Throwable retain-err on-exit-err)))
              (if-let [^Throwable p @primary-err]
                (.addSuppressed p retain-err)
                (throw retain-err)))
            (try
              (delete-work-dir! (.toPath dir))
              (catch Throwable cleanup-err
                (if-let [^Throwable p @primary-err]
                  (.addSuppressed p cleanup-err)
                  (throw cleanup-err))))))))))

(defn run
  "Run argv in dir. Capture stdout for queries or combined diagnostics for an
  expected rejection. A nil environment value removes an inherited variable."
  ([dir argv] (run dir argv {}))
  ([dir argv {:keys [env capture? rejection]}]
   (let [builder (doto (ProcessBuilder. ^java.util.List (mapv str argv))
                   (.directory dir)
                   (.inheritIO))
         environment (.environment builder)]
     (doseq [[k v] env]
       (if (nil? v) (.remove environment k) (.put environment k v)))
     (when (or capture? rejection)
       (.redirectOutput builder ProcessBuilder$Redirect/PIPE))
     (.redirectErrorStream builder (boolean rejection))
     (let [out-box (promise)
           out-thread (volatile! nil)
           process (.start builder)]
       (try
         (when (or capture? rejection)
           (let [t (doto (Thread. ^Runnable
                                  (fn []
                                    (try
                                      (with-open [stream (.getInputStream process)]
                                        (deliver out-box [:ok (slurp stream :encoding "UTF-8")]))
                                      (catch Throwable e
                                        (deliver out-box [:err e]))))
                                  "cordis-build-stdout")
                     (.setDaemon true))]
             (vreset! out-thread t)
             (.start t)))
         (let [status (.waitFor process)
               output (when (or capture? rejection)
                        (let [[tag val] @out-box]
                          (if (= :ok tag) val (throw val))))]
           (if rejection
             (require! (and (not (zero? status)) (every? #(str/includes? output %) rejection))
                       (str "Expected rejection from " (pr-str argv) "\n" output))
             (require! (zero? status) (str "Command exited " status " " (pr-str argv))))
           (when output (str/trim output)))
         (catch Throwable t
           (let [interrupted? (volatile! (instance? InterruptedException t))
                 cleanup-interrupt-recorded? (volatile! false)]
             (try
               (when (.isAlive process)
                 (.destroyForcibly process)
                 (let [deadline-ns (+ (System/nanoTime) (.toNanos TimeUnit/SECONDS 5))]
                   (loop []
                     (when (.isAlive process)
                       (let [rem-ns (- deadline-ns (System/nanoTime))]
                         (if (<= rem-ns 0)
                           (binding [*out* *err*]
                             (println (str "Warning: forcibly destroyed child process (pid "
                                           (.pid process) ") did not exit within 5s cleanup budget")))
                           (let [exited? (try (.waitFor process (min 250 (max 1 (.toMillis TimeUnit/NANOSECONDS rem-ns)))
                                                        TimeUnit/MILLISECONDS)
                                              (catch InterruptedException ie
                                                (when-not @cleanup-interrupt-recorded?
                                                  (vreset! cleanup-interrupt-recorded? true)
                                                  (.addSuppressed t ie))
                                                (vreset! interrupted? true)
                                                false))]
                             (when-not exited? (recur)))))))))
               (try (.close (.getInputStream process)) (catch Throwable _ nil))
               (when-let [^Thread ot @out-thread]
                 (.interrupt ot))
               (catch Throwable cleanup-err
                 (.addSuppressed t cleanup-err))
               (finally
                 (when (and *surviving-children*
                            (try (.isAlive process) (catch Throwable _ true)))
                   (swap! *surviving-children* conj process))
                 (when @interrupted?
                   (.interrupt (Thread/currentThread))))))
           (throw t)))))))

(defn files-under [dir]
  (filter #(.isFile ^File %) (file-seq dir)))

(defn relative-name [^File dir ^File file]
  (str (.relativize (.toPath dir) (.toPath file))))
