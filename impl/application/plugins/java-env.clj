(require '[clojure.java.io :as io]
         '[cordis.fs :as fs])

(defn- java-executable
  ([] (java-executable (System/getProperty "java.home") (System/getProperty "os.name")))
  ([java-home os-name]
   (let [windows? (fs/windows-os? os-name)
         exe (io/file java-home "bin" "java.exe")
         bin (io/file java-home "bin" "java")]
     (str (if (and windows? (or (.isFile exe) (not (.isFile bin)))) exe bin)))))

{:provides {:runtime/java
            (fn
              ([] [(java-executable) "--source" (str (.feature (Runtime/version)))])
              ([java-home os-name] [(java-executable java-home os-name) "--source" (str (.feature (Runtime/version)))]))}
 :options {:runtime/java {:accepts? ifn?}}}
