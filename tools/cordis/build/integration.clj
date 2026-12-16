(ns cordis.build.integration
  (:require [clojure.java.io :as io]
            [clojure.string :as str]
            [cordis.build.common :as build])
  (:import [java.io File]))

(def modules ["Repairs.EntangledCleanupBoundary" "Repairs.GuardedCanonicalSchedule"
              "Repairs.SupportLinearization" "AxiomAudit"])

(defn- companion! [dir]
  (let [source (io/file build/proofs "Cordis")]
    (doseq [file (build/files-under source) :when (str/ends-with? (.getName ^File file) ".lean")]
      (let [dest (io/file dir "PaperCordis" (build/relative-name source file))]
        (io/make-parents dest)
        (spit dest (str/replace (slurp file :encoding "UTF-8") #"\bCordis\b" "PaperCordis") :encoding "UTF-8"))))
  (io/copy (io/file build/proofs "lean-toolchain") (io/file dir "lean-toolchain"))
  (spit (io/file dir "lakefile.toml")
        "name = \"paper_cordis_bridge\"\n[leanOptions]\nautoImplicit = false\nwarningAsError = true\n[[lean_lib]]\nname = \"PaperCordis\"\nmoreLeanArgs = [\"--trust=0\"]\n")
  (build/run dir (into ["lake" "build"] (map #(str "PaperCordis." %) modules))))

(defn- check! [implementation]
  (build/require! (.isFile (io/file implementation "Cordis/PaperLiveTrace.lean"))
                  "Expected the formal directory containing Cordis/PaperLiveTrace.lean")
  (build/require! (apply = (map #(str/trim (slurp (io/file % "lean-toolchain") :encoding "UTF-8")) [implementation build/proofs]))
                  "The paper and implementation must use the same Lean toolchain")
  (build/run implementation ["lake" "build" "Cordis.PaperLiveTrace" "Cordis.PaperLiveSupport"])
  (build/with-work-dir "cordis-bridge-"
    (fn [dir]
      (companion! dir)
      (build/run build/proofs ["lean" "--trust=0" "-DautoImplicit=false" "-DwarningAsError=true"
                               "bindings/integration/CordisImplementationBridge.lean"]
                 {:env {"LEAN_PATH" (str/join File/pathSeparator
                                             (map #(io/file % ".lake/build/lib/lean") [implementation dir]))}}))))

(defn -main [caller & args]
  (build/cli "Usage: proofs/bindings/integration/check IMPLEMENTATION_FORMAL"
    (fn [options paths] (and (build/positional? options) (= 1 (count paths))))
    args
    (fn [[path]] (check! (build/resolve-file caller path)))))
