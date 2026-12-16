(require '[cordis :as cordis])

(def ^:private lookup (cordis/current-lookup))

{:requires #{:runtime/resolve-bin}
 :provides {:runtime/python (fn [] [((lookup :runtime/resolve-bin) "python-3.15" "python") "-I" "-B"])}
 :options {:runtime/python {:accepts? ifn?}}}
