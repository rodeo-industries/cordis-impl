(ns cordis.verify.reader
  (:require [clojure.java.io :as io])
  (:import (java.io PushbackReader)))

(defn unsupported [form]
  (throw (ex-info (str "Untranslated Cordis form " (pr-str form)) {})))

(defn- syntax [form]
  ;; Clojure's value equality equates a list with a vector of the same
  ;; elements. As source, one calls a function and the other builds data.
  (cond
    (seq? form) [::list (mapv syntax form)]
    (vector? form) [::vector (mapv syntax form)]
    (map? form) [::map (into {} (map (fn [[k v]] [(syntax k) (syntax v)])) form)]
    (set? form) [::set (into #{} (map syntax) form)]
    :else form))

(defn same-form? [left right] (= (syntax left) (syntax right)))

(defn expect [value expected]
  (when-not (same-form? value expected) (unsupported value)))

(defn- read-form [r eof]
  (let [form (read r false eof)]
    (when (some meta (tree-seq coll? seq form)) (unsupported form))
    form))

(defn read-source [path]
  (binding [*read-eval* false]
    (with-open [r (PushbackReader. (io/reader path))]
      (let [eof (Object.)
            header (read-form r eof)]
        (when-not (and (seq? header) (= '(ns cordis.core) (take 2 header))
                       (every? string? (drop 2 header)))
          (unsupported header))
        (loop [defs {}]
          (let [form (read-form r eof)]
            (if (identical? form eof)
              defs
              (let [[tag id & more] (when (seq? form) form)
                    tag-for-id (case id initial 'def (component step) 'defn 'defn-)
                    body (vec (if (string? (first more)) (rest more) more))]
                (when-not (and (= tag-for-id tag) (symbol? id)
                               (not (contains? defs id)) (= (if (= tag 'def) 1 2) (count body)))
                  (unsupported form))
                (recur (assoc defs id body))))))))))

(defn dispatch [body on expected default]
  (when-not (and (seq? body) (= ['case on] (vec (take 2 body)))) (unsupported body))
  (let [entries (drop 2 body)
        entries (if (= default :no-default) entries
                    (do (expect (last entries) default) (butlast entries)))
        branches (partition-all 2 entries)]
    (expect (set (map first branches)) expected)
    (expect (count entries) (* 2 (count expected)))
    branches))

(defn lookup! [table form]
  (if-let [entry (find table form)]
    (do (expect form (key entry)) (val entry))
    (unsupported form)))
