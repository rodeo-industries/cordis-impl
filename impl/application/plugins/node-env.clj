(require '[cordis :as cordis])

(def ^:private lookup (cordis/current-lookup))

{:requires #{:runtime/resolve-bin}
 :provides {:runtime/node (fn [] [((lookup :runtime/resolve-bin) "node-24" "node")])}
 :options {:runtime/node {:accepts? ifn?}}}
