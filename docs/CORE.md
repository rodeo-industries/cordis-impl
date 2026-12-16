# Cordis core

Cordis advances an immutable registry one command at a time. The runtime is one Clojure namespace. A host supplies a program and chooses the next command. Lean checks the relationship to the calculus during development.

## Run a fiber

From the repository root, start a REPL with `clojure -M`. The same command works from `impl/core/`.

```clojure
(require '[cordis.core :as c])

(def service (c/component #{} #{:answer} :demo/start))
(def program {:demo/start {:action [:provide :answer 42]}})

(def live
  (reduce (fn [state command] (c/step program state command))
          c/initial
          [[:insert :service service]
           [:begin :service {}]
           [:finish :service]]))

(get-in live [:fibers :service :table :answer]) ; => 42
(c/step program live [:retire :service])        ; marks the resident service retired
```

`initial`, `component`, and `step` are the public API. Use states produced by `initial` and `step`. A successful command increments the clock once. A disabled or malformed command returns `nil`, so the caller can keep the previous state.

## Commands

Actors, keys and code labels are Clojure keywords. `component` constructs the three fields of `Calculus.Component` from a required-key set, a provided-key set and an entry label. It returns `nil` for invalid arguments. Declarations supplied as maps have exactly the keys `:requires`, `:provides`, and `:entry`. [Component and lifecycle rules](../proofs/Cordis/Calculus.lean)

| Command | Effect and enabling conditions |
| --- | --- |
| `[:insert actor declaration]` | Create an inactive root at a free name. Every resident declaration reserves its provided keys until removal. |
| `[:retire actor]` | Mark the current resident at that name retired. Its bindings remain available while it is active. |
| `[:remove actor]` | Remove the retired, inactive resident once its table is empty and it has no children. |
| `[:begin actor view]` | Start an inactive, unretired fiber. The view must map every required key to an active provider holding that binding. |
| `[:iter actor draw]` | While reloading with a valid target, land one stage with a next label. |
| `[:finish actor draw]` | Under the same guards, land a terminal stage and mark the fiber active. |
| `[:divert actor]` | When a reloading fiber loses its target, start unloading with its existing stack. |
| `[:divert-land actor draw]` | Under the same diversion guard, land the current stage and retain its inverse before unloading. Both commands implement the calculus’s Divert rule. |
| `[:leave actor]` | An active fiber that loses its target enters unloading. |
| `[:unload actor]` | Once no other fiber routes a required key to this actor through its committed view, replay the saved inverses newest first and return to inactive. |

`draw` supplies a child name for an instantiation. Other actions can omit it. External retirement and removal use the actor name defined by `Command.Step`. A saved child-retirement inverse carries its creation stamp and only retires that same child during unload. [Orchestration commands](../proofs/Cordis/OrchestrationSorting.lean) · [Guarded unload](../proofs/Cordis/Repairs/GuardedSuffix.lean) · [Capture replay](../proofs/Cordis/Repairs/IncarnationReplay.lean)

When upgrading from 0.2.0, replace calls to `handle` and birth-stamped commands with `[:retire actor]` and `[:remove actor]`. Passing a third element to either command returns `nil`. A name reused between two commands identifies the resident at the time of the later command.

## Programs and plugins

A program maps code labels to instructions with `:action` and optional `:next`. Keep the same program throughout a run. A continuation maps a tagged outcome to a keyword or `nil`. A literal label denotes a constant continuation, and an omitted or `nil` continuation denotes a terminal stage. A missing instruction disables that landing. The host composes plugin labels and chooses commands. [Stage primitives and continuations](../proofs/Cordis/Stages.lean)

| Action | Outcome and inverse |
| --- | --- |
| `[:unit]` | Returns `[:unit]` and records a no-op. |
| `[:provide key value]` | Requires a declared, vacant local key. Returns `[:value value]` and records removal of the binding. Both `nil` and `false` are valid stored values. |
| `[:operate key f]` | Reads the actor’s provision or a requirement routed through its committed view. A successful `(f before)` returns `[after inverse outcome]`. The stage returns `[:value outcome]`. Its inverse receives the current value at cleanup. A `nil` reply declines the operation. |
| `[:instantiate declaration]` | Requires a fresh draw and disjoint provisions. Creates an inactive child, returns `[:child name]` and records the child’s retirement with its birth stamp. |

The core passes an operation its selected value and a continuation its tagged outcome. Callbacks, including inverses, must be pure and operate on immutable values. A malformed operation reply or continuation result disables the landing. For properties that require inverse or commutation laws, the plugin author must establish those laws for the chosen value type.

## Verification and distribution

From the repository root run `clojure -M:test` for the native tests. Run `proofs/bindings/core/check --mutations` for the full offline check. It needs the Clojure CLI with a JDK, and the Lean toolchain declared in `proofs/`. The tests also run against the packaged source JAR with an empty executable search path.

The verifier reads the actual Clojure guards, stage returns, control changes, secondary-index updates (`:provided`, `:relied-by`, `:children`), and inverse branches into a typed Lean relation. The storage model represents keyword maps as partial functions, stored values as present even when the Clojure value is `nil`, and proves inductively (`WellIndexed`) that all three secondary indexes agree with the fiber table on every reachable cut so all ten kernel rules execute in O(|local|) time. The following statements are machine-checked against the local Cordis proofs.

| Theorem | Guarantee |
| --- | --- |
| `source_landing_iff` | At a defined, well-typed instruction and resident actor, the four stage forms admit exactly the modeled landings for the chosen draw, including their outcomes as projected through the continuation. |
| `guarded_step_iff` | A guarded Cordis event is possible exactly when a reflected command produces that event, registry, live births, and stamped inverse stacks. The command supplies the view, child draw, or Divert choice used by the step. |
| `route_target_iff` | A routing map meets the target guard exactly when it supplies every required route and the corresponding Cordis view meets `Calculus.Target`. |
| `history` and `invariants` | Every finite run from the empty registry yields a guarded history. Its bindings belong to their declared owners, provision declarations are disjoint, and every resident child has a resident parent. |

The equivalence applies to typed cuts and programs with a well-formed instruction at each executed label. A finite routing map represents the Lean view on the component’s required keys. Use standard persistent maps and sets with Clojure keyword equality. The proof trusts the source translator, the Clojure reader and JVM collection semantics, and the representation of host callbacks as pure functions. [Step equivalence](../proofs/bindings/core/Exactness.lean) · [Finite histories and invariants](../proofs/bindings/core/Soundness.lean) · [Guard and undo correspondence](../proofs/bindings/core/Bridge.lean)

The release check reads the entire runtime namespace, checks its public API and rejects unrecognized forms. It compares both local classpaths with the verified source and the bare Clojure dependency. Mutation checks exercise both directions of the equivalence, including a change that disables a legal Begin.

Build the reproducible `cordis/core` 0.3.0 source JAR with `impl/core/package` from the repository root. The default output is `dist/cordis-core-0.3.0.jar`. The JAR contains the runtime namespace, its Maven dependency declaration and the project license. A consumer can also use a Clojure CLI dependency such as `{cordis/core {:local/root "/path/to/cordis-lean/impl/core"}}`. A live application requires only Clojure and the JVM.
