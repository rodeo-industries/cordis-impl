# `cordis` application and plugin specification

`cordis` is the application that registers named entrypoints and composes plugins. `cordis/core` is its verified lifecycle kernel. In Clojure, the kernel namespace is spelled `cordis.core` and a call is spelled `cordis.core/step`. The application owns plugin semantics. The kernel supplies the rules for binding lifecycles, and Lean checks those rules offline. [Application API](../impl/application/src/cordis.clj) · [Registry operations](../impl/application/src/cordis/registry.clj) · [Kernel API](CORE.md)

## Entrypoints

`register-entrypoint(name, base, options?)` introduces a stable name and its base definition in the current application. The registrar carries the application scope. A duplicate name is an error. `entrypoint-value(name)` returns the current value, including a callable when the entrypoint supplies behavior. An unknown name is an error. Authors can list registered names and inspect their options and ordered attachments.

| Option | Meaning | Default |
| --- | --- | --- |
| `:accepts?` | A pure predicate on the proposed definition. Registration checks the base, and each transformation must produce an accepted replacement. | Accept every definition |
| `:unmodifiable` | Protect the definition from edits and plugin attachments. | `false` |
| `:allow-constraint-rewrite` | Permit an attachment to explicitly replace or clear the acceptance predicate along with its proposed definition. The new predicate checks that same replacement and subsequent ones. | `false` |

A predicate can express structural patterns or domain rules. Registration and lookup use the same interface for data and functions. An acceptance check on a callable does not establish its behavior on future calls.

`cordis/application` returns a map of operations bound to one application. Registration takes a keyword name and returns it on success. `list-entrypoints` returns a sorted vector of active names. `inspect-entrypoint` returns `:name`, `:base`, original `:options`, `:effective-options`, the `:owner` handle (or `nil` for an application registration), and the ordered `:attachments` handles. `list-fibers` returns a sorted vector of resident `cordis.core` fibers with their `:actor`, `:phase`, `:requires`, `:provides`, `:missing`, `:view`, `:parent`, and `:source-id`. `list-plugins` returns a sorted vector of loaded file plugins with their `:id`, resolved `:file`, `:attached?`, `:active?`, and `:phases`. `inspect-kernel` returns the raw immutable `cordis.core` cut `{:time … :fibers …}`. Lookup distinguishes a registered `nil` from an unknown or inactive name: `entrypoint-value`, `inspect-entrypoint`, and legacy `attach!` throw `{:name k :reason :inactive}` when `k` is reserved by a resident fiber whose dependencies are not yet `:active`.

## Declarative plugins and verified lifecycle

Every entrypoint and plugin attachment runs as a `cordis.core` fiber driven by a stage program (stage labels are never reused, and unreachable stages are reclaimed) and a quiescence scheduler. In addition to legacy `:target`/`:transform`/`:install` attachments, a plugin may declare its service interface directly:

| Key | Meaning |
| --- | --- |
| `:requires` | Set of entrypoint keywords that must be `:active` before the fiber activates. Every target in `:extends` is automatically required. |
| `:provides` | Map from provided entrypoint keyword to its base value, executed via `cordis.core` `:provide` stages. |
| `:options` | Optional map from provided entrypoint keyword to entrypoint options (`:accepts?`, `:unmodifiable`, `:allow-constraint-rewrite`). |
| `:extends` | Map from target entrypoint keyword to a reversible `:operate` extension: `{:assoc [k v]}`, `{:merge map}`, `{:merge-defaults map}`, `{:conj item}`, or `{:transform f}` (with optional `:replace-accepts?`). |
| `:children` | Optional vector of declarative child descriptors (`:requires`, `:provides`, `:options`, `:extends`) instantiated as child `cordis.core` fibers with their own dependencies and automatic birth-stamped retirement when the parent unloads. |

```clojure
{:requires #{:chat/extensions :tools/run :runtime/python}
 :extends {:chat/extensions {:assoc [:search-isp-record {:tools directory-tools}]}}}
```

Declarative plugins can be loaded in any order. A fiber whose `:requires` are not yet `:active` remains resident and `:inactive` inside `cordis.core` until providers arrive, at which point quiescence automatically steps `:begin`, `:iter`*, and `:finish`. When a provider is detached or reloaded, `cordis.core` enforces `Relied`-ordered teardown: dependent fibers `:leave` and `:unload` (running their saved `:operate` inverses and birth-stamped child retirements) before the provider unloads, and automatically reactivate once a replacement provider becomes `:active`.

## Plugins and attachments

A **plugin definition** names one target and provides a pure transformation of its current definition. An **attachment** is one installation of that plugin. `attach!(plugin)` resolves the target in the application and returns a distinct handle on success. With attachments A then B, the current definition is `B(A(base))`.

Start a REPL with `clojure -M` from the `impl/application/` directory. A consuming project's `deps.edn` can use `cordis/application {:local/root "/path/to/cordis-lean/impl/application"}`.

```clojure
(require '[cordis :as cordis])

(let [{:keys [register-entrypoint attach! detach! entrypoint-value]} (cordis/application)
      larger-text {:target :ui/font-size :transform #(+ % 2)}]
  (register-entrypoint :ui/font-size 14 {:accepts? pos-int?})
  (let [reading (attach! larger-text)
        slides  (attach! larger-text)]
    (assert (= 18 (entrypoint-value :ui/font-size)))
    (detach! reading)
    (assert (= 16 (entrypoint-value :ui/font-size)))
    (detach! slides)
    (entrypoint-value :ui/font-size))) ; 14
```

An attachment may specify `:replace-accepts?` alongside `:transform` when its target allows constraint rewrites. Omit the field to keep the current predicate, supply a predicate to replace it, or pass `nil` to clear it. The new check applies to the result of that same transform. Predicates use Clojure truth semantics.

`detach!(handle)` removes that installation and replays the survivors from the base with its original options. This also reconstructs any authorized changes to the predicate. An edit becomes visible only after the entire proposed composition passes. If a transformation throws or a check fails, callers retain the previously published composition.

An attachment may register additional entrypoints using an owner-scoped registrar during installation. Its installer runs when attached and again when its file is explicitly reloaded. Ordinary transformation replay uses the existing registrations. Detaching the owner withdraws those names. If they have attachments of their own, ordinary detach fails and the caller can explicitly request cascading removal.

Supply `:install (fn [register-entrypoint] ...)` on the plugin, for example `:install (fn [register] (register :slides/title-size 32 {:accepts? pos-int?}))`. The registrar accepts calls synchronously on the installation thread during that callback. It stages owned names in the same edit as the target replacement. Use `(detach! handle {:cascade? true})` to remove attached descendants. Handles belong to the application that issued them.

Each lookup reads one published snapshot. A caller holding an earlier value can keep using it. Writers serialize per application, and callbacks read the last published snapshot. Use the supplied registrar for installation-time edits. External effects performed by user code fall outside the snapshot's rollback guarantee.

## File plugins

Each application provides `load-plugin` and `reload-plugin!`. Both take a logical plugin ID as a string and return its descriptor. Use `(register-plugin! id)` to load and attach a file plugin in one edit. For legacy `:target`/`:transform` descriptors (without `:requires`, `:provides`, `:extends`, or `:children`), `(attach! plugin)` and `(register-plugin! id)` require a valid keyword `:target` and fail immediately if that entrypoint is missing or inactive (reporting `{:name target :reason :inactive}` when reserved). `(attach! plugin target)` overrides `:target` with an explicit entrypoint on any descriptor declaring `:target`—both legacy transforms and declarative/mixed descriptors (including child extensions of that primary target). Declarative descriptors (`:provides`, `:extends`, `:requires`, `:children`) do not need `:target`: a file declaring only `:provides` registers and activates immediately, while a declarative extension or dependent provider remains resident and `:inactive` until all its required entrypoints become `:active`. The selected entrypoint enforces its own constraints.

Pass an ordered vector of directories to `(cordis/application {:plugin-path ["./plugins" "/opt/cordis/plugins"]})`, or use `(cordis/application)` to read the colon-separated `CORDIS_PLUGIN_PATH` environment variable. Directories may be strings, `java.io.File` objects, or `java.nio.file.Path` objects on their own filesystem. An unset variable or an explicit empty vector gives an empty search path. An empty path component denotes the working directory.

| Logical ID | File relative to each directory |
| --- | --- |
| `cordis/plugins/search` | `search.clj` |
| `cordis/plugins/vendor/search` | `vendor/search.clj` |
| `cordis/plugins/vendor/ui/theme` | `vendor/ui/theme.clj` |

The part after `cordis/plugins/` consists of nonempty path components. The components `.` and `..` are invalid. Application creation evaluates no plugins. Each request resolves the first matching file in the current search path. Ordinary loading caches its descriptor per application, logical ID, and canonical file. If a file appears in an earlier directory, the next load selects it. An error in that file is reported to the caller. Existing attachments keep their current behavior until explicit reload.

A plugin file is trusted UTF-8 Clojure source. Its last expression supplies the descriptor. Cordis provides a fresh namespace for each evaluation. Put helper definitions and `require` forms directly in that namespace, and use stable entrypoint names such as `:search/limit`. During evaluation, `(cordis/current-lookup)` returns the application's `entrypoint-value` function so provided callbacks without an explicit context parameter can still resolve `:requires` dependencies dynamically across hot-reloads. A file plugin can call `(cordis/current-plugin-state)` at evaluation to obtain an atom shared across generations of that logical ID in this application. Use it for runtime resources such as a worker serving in-flight requests. Resource side effects have the same rollback boundary as installer side effects. Load a descriptor that uses either accessor in each receiving application. An explicit `ns` declaration switches to a shared JVM namespace, where redefining helpers can affect earlier generations.

Save this plugin as `plugins/vendor/search.clj` to let its installer own the search limit.

```clojure
{:target :search/find
 :transform identity
 :install (fn [register]
            (register :search/limit 10 {:accepts? pos-int?}))}
```

```clojure
(require '[cordis :as cordis])
(def app (cordis/application {:plugin-path ["plugins"]}))
(def search-id "cordis/plugins/vendor/search")

(let [{:keys [load-plugin register-entrypoint attach! entrypoint-value]} app
      search (load-plugin search-id)]
  (register-entrypoint :search/find identity)
  (attach! search)
  (attach! {:target :search/limit :transform #(* 2 %)})
  (entrypoint-value :search/limit)) ; 20
```

Change `10` to `25` in the file and reload it in the same application.

```clojure
((:reload-plugin! app) search-id)
((:entrypoint-value app) :search/limit) ; 50
```

Explicit reload evaluates the selected file again. It updates every live attachment of that logical ID, including installations originally loaded from a different directory. Handles and attachment order are preserved. With zero installations, reload refreshes only the cached definition.

The new installer runs once per live handle. Each name it registers again keeps its owner and attachments. The host checks the new base and options, then reapplies that name's attached transformations in order. The installer can add names and omit previously owned names to withdraw them. Each name stays reserved for its owner until all installers in that reload have returned. A protected (`:unmodifiable`) declaration can be retained with the same base and options. Changing the declared target while any live handle follows that declaration fails. Explicit overrides keep their selected entrypoints across reloads. Withdrawing a name with live attachments also fails. Detach the affected installations to make either change.

The host publishes the descriptor, registrations, and effective values together. A failed evaluation, installer, transformation, predicate check, or kernel transition preserves the previously published cache and bindings and discards the candidate namespace. Each successful file evaluation retains its namespace for the life of the JVM so callers holding earlier functions can continue to use their helpers.

## Startup

Add this checkout's `bin/` directory to `PATH` to use the `cordis` command. It defaults to `cordis/plugins/startup`, which reads a list of plugins to register. To select another startup plugin, put `--startup-plugin ID` first. The command searches the bundled plugin directory first, followed by directories in `CORDIS_PLUGIN_PATH`. Relative paths resolve from the directory where you run the command.

The launcher creates an application, registers `:app/run` with a base runner that returns `0`, and calls `register-plugin!` with the startup ID. The startup plugin declares `:target :app/run` and supplies a transformation that wraps or replaces the runner. For example, save this as `plugins/hello.clj` in your working directory.

```clojure
{:target :app/run
 :install (fn [register]
            (register :hello/greeting "Hello"))
 :transform (fn [_]
              (fn [{:keys [args entrypoint-value]}]
                (println (entrypoint-value :hello/greeting)
                         (or (first args) "world"))
                0))}
```

Either command prints `Hello Ada`.

```sh
export CORDIS_PLUGIN_PATH=./plugins
cordis cordis/plugins/hello -- Ada
cordis --startup-plugin cordis/plugins/hello Ada
```

After registration succeeds, Cordis calls the resulting runner with a map containing `:args` as a vector of strings, `:safe-mode?` (true when `--safe-mode` or `CORDIS_SAFE_MODE=1` is set), `:entrypoint-value` for live lookup, `:register-plugin!` to register another plugin by ID, `:startup-id`, the bound `:list-entrypoints`, `:list-fibers`, `:list-plugins`, and `:reload-plugin!` operations, and a dedicated `:host/admin` map exposing in-memory authoring operations (`:define-plugin!`, `:reload-plugin-source!`, `:detach-plugin!`, `:plugin-source`, `:attach!`, `:detach!`). The CLI uses the runner's integer result as the process exit status.

### In-memory plugin authoring

`(cordis/application {:plugin-path [...] :generation-budget 256})` also binds in-memory plugin lifecycle operations over the same `cordis.registry` atomic reload and rollback semantics without modifying `cordis.core` or `cordis.registry`:

- `(define-plugin! id source-str)` evaluates a Clojure plugin descriptor string in a fresh anonymous namespace, attaches it under logical ID `id`, and tracks `{:origin :memory :revision 1 :handles [...]}`.
- `(reload-plugin-source! id source-str {:expected-revision n})` checks optimistic revision matching, evaluates `source-str`, and atomically reloads all attached handles for `id` (rolling back cleanly on error).
- `(detach-plugin! id {:cascade? bool})` detaches all owned handles for `id`.
- `:generation-budget` caps total in-memory evaluations per JVM (default `256`).

Embedded callers can use `(cordis.main/run app startup-id args)` with an application whose `:app/run` slot is free. It returns the runner's result to the caller.

### Startup plugin lists

The default startup plugin registers a list of plugins in order before invoking the resulting `:app/run`. The `--` separator ends the startup plugin's options and passes the rest of the arguments to the final runner.

The startup plugin uses the first available source in this order.

1. Plugin IDs supplied as CLI arguments before `--`.
2. A UTF-8 list read to EOF from a descriptor named by `--plugins-fd FD`. This option uses `/dev/fd`, including descriptor `0` for stdin.
3. The `CORDIS_PLUGINS` environment variable.

The descriptor and environment formats take one ID per line and ignore blank lines and surrounding whitespace. Each source supplies the entire list. An empty selected descriptor supplies zero plugins. Registration stops at the first error, and the final runner starts only after every registration succeeds.

The shell can open a descriptor from a file containing `cordis/plugins/hello` on its own line.

```sh
cordis --plugins-fd 3 -- Ada 3<plugins.txt
CORDIS_PLUGINS='cordis/plugins/hello' cordis -- Ada
```

From the repository root run `clojure -M:host-test` for the host, `clojure -M:test` for the kernel, and `proofs/bindings/core/check --mutations` for offline verification.


## Disjoint-Ownership Slots, Declarative Resources, & Capability Policies

See [DEREGISTRATION_ALGEBRA.md](DEREGISTRATION_ALGEBRA.md) for the full natural-language and Lean 4 formal specification (`CordisHost.{Separation, Drain, Reconcile, Capability, HostRefinement}`).

- **Disjoint slots (`:ownership :disjoint`):** Reject `Sorted` maps, permit only `:assoc-unique` and `:merge-unique` extensions, enforce `.invalidEntry`-before-`.keyConflict` precedence in canonical key order, check `contains?` (preserving `nil`-value presence), and never defer permanent disjoint errors during probes.
- **Declarative `:resources`:** Plugins declare passive host-managed resources (`:state-cell`, `:executor`, `:scheduler`, `:http-client` on JDK 21+, `:process-table`, or custom `:resource-adapters`) instead of `dispose()` hooks or `cordis/current-plugin-state`. Access them via `(cordis/current-resource id)`, `(:with-resource app)`, `(:with-pinned-snapshot app)`, `(:submit-leased! app)`, `(:schedule-once-leased! app)`, and `(:schedule-periodic-leased! app)`.
- **Application lifecycle:** `(:inspect-resources app)`, `(:faults app)`, `(:resolve-fault! app)`, and 4-step idempotent `(:close! app)` (`BeginSettling` -> settlement hooks -> `BeginCloseWithdraw` -> `FinishClose`).
- **Capability policies:** Pass `:capability-policy` (`:pure-data`, `:pure-wiring`, `:managed-resources`, `:host-managed`, `:unrestricted`, or `{:max-wiring #{...} :max-latent #{...}}`) and optional `:evaluator` (including the opt-in `cordis.sci-evaluator` under root `:sci`) to `(cordis/application ...)`.
