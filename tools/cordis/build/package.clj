(ns cordis.build.package
  (:require [clojure.java.io :as io]
            [clojure.xml :as xml]
            [cordis.build.common :as build])
  (:import [java.nio.file AtomicMoveNotSupportedException CopyOption FileSystemException Files NoSuchFileException Path StandardCopyOption]
           [java.nio.file.attribute FileAttribute PosixFilePermissions]
           [java.time LocalDateTime]
           [java.util.zip CRC32 ZipEntry ZipOutputStream]))

(def pom-name "META-INF/maven/cordis/core/pom.xml")
(def pom (io/file build/project "pom.xml"))

(defn children [node tag]
  (filter #(= tag (:tag %)) (:content node)))

(defn element-text [node tag]
  (first (:content (first (children node tag)))))

(def ^:private zip-local-time
  ;; ZIP stores local calendar fields. Use the exact same fields in every time zone.
  (LocalDateTime/of 2000 1 1 0 0))

(def ^:private ^"[Ljava.nio.file.CopyOption;" atomic-move-opts
  (into-array CopyOption [StandardCopyOption/ATOMIC_MOVE StandardCopyOption/REPLACE_EXISTING]))

(defn- write-entry! [^ZipOutputStream jar ^String name file]
  (let [bytes (Files/readAllBytes (.toPath ^java.io.File file))
        crc (doto (CRC32.) (.update bytes))
        entry (doto (ZipEntry. name)
                (.setTimeLocal zip-local-time)
                (.setMethod ZipEntry/STORED)
                (.setSize (alength bytes))
                (.setCrc (.getValue crc)))]
    (.putNextEntry jar entry)
    (.write jar bytes)
    (.closeEntry jar)))

(defn- atomic-publish! [^Path temp ^Path target]
  (loop [attempt 0]
    (let [outcome (try
                    (Files/move temp target atomic-move-opts)
                    ::ok
                    (catch AtomicMoveNotSupportedException e (throw e))
                    (catch NoSuchFileException e (throw e))
                    (catch FileSystemException e
                      (if (< attempt 5)
                        ::retry
                        (throw e))))]
      (when (= ::retry outcome)
        (try
          (Thread/sleep (long (min 160 (* 10 (bit-shift-left 1 attempt)))))
          (catch InterruptedException ie
            (.interrupt (Thread/currentThread))
            (throw ie)))
        (recur (inc attempt))))))

(defn package! [^java.io.File output]
  (let [^Path target (.toAbsolutePath (.toPath output))
        ^Path dir (.getParent target)]
    (Files/createDirectories dir (make-array FileAttribute 0))
    (let [temp (Files/createTempFile dir ".cordis-" ".jar" (make-array FileAttribute 0))
          entries (sorted-map pom-name pom "LICENSE" (io/file build/root "LICENSE")
                              "cordis/core.clj" (io/file build/project "src/cordis/core.clj"))]
      (let [primary (volatile! nil)]
        (try
          (with-open [jar (ZipOutputStream. (io/output-stream (.toFile temp)))]
            (doseq [[name file] entries] (write-entry! jar name file)))
          (when (.supportsFileAttributeView (Files/getFileStore dir) "posix")
            (Files/setPosixFilePermissions temp (PosixFilePermissions/fromString "rw-r--r--")))
          (atomic-publish! temp target)
          output
          (catch Throwable t
            (vreset! primary t)
            (throw t))
          (finally
            (try
              (Files/deleteIfExists temp)
              (catch Throwable cleanup-err
                (if-let [^Throwable p @primary]
                  (.addSuppressed p cleanup-err)
                  (throw cleanup-err))))))))))

(defn -main [caller & args]
  (build/cli "Usage: impl/core/package [output.jar]"
    (fn [options paths] (and (build/positional? options) (<= (count paths) 1)))
    args
    (fn [[path]]
      (let [version (element-text (xml/parse pom) :version)
            output (if path
                     (build/resolve-file caller path)
                     (io/file build/root "dist" (str "cordis-core-" version ".jar")))]
        (println (str (package! output)))))))
