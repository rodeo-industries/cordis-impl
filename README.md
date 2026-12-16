# Cordis

Cordis is a system for composing application entrypoints and plugins over a guarded lifecycle calculus. This repository contains the Lean 4 formalization of Cordis, its Clojure implementation, and the proofs and conformance bridges connecting the implementation to the formalization:

1. **Paper & Lean 4 formalization** (`2608.25512v1.pdf`, `proofs/Cordis/`, `proofs/CordisRuntime/`) — Mechanization of *A Programming Paradigm for Spatiotemporal Composability*, including verified counterexamples and scoped repairs.
2. **Verified Clojure kernel & reflection bridge** (`impl/core/`, `proofs/bindings/core/`, `tools/cordis/build/verify.clj`) — Immutable implementation of the guarded Cordis lifecycle state machine (`cordis.core`), checked directly against Lean via source AST reflection, JAR byte-identity, and mutation testing.
3. **Application host, host Lean proofs & conformance bridge** (`impl/application/`, `proofs/CordisHost/`, `proofs/CordisHostCheck/`, `proofs/bindings/host/`) — Declarative plugin host (`cordis`, `cordis.registry`, `cordis.plugin-files`) executing multi-stage `cordis.core` fibers (`:provide`, reversible `:operate`, `:instantiate`, `Relied`-ordered teardown, quiescence, and reachable-stage GC), backed by the standalone `CordisHost` Lean 4 library and executable Clojure-vs-Lean differential conformance.

## Documentation

- [Paper: *A Programming Paradigm for Spatiotemporal Composability*](2608.25512v1.pdf)
- [Proofs and paper correspondence](docs/PAPER_CORRESPONDENCE.md), including [counterexamples](docs/COUNTEREXAMPLES.md) and [repairs](docs/REPAIRS.md)
- [Clojure core and its verification boundary](docs/CORE.md)
- [Application host and plugin API](docs/APPLICATION.md)
- [Algebraic foundations for hook-free plugin deregistration](docs/DEREGISTRATION_ALGEBRA.md)
- [Lean maintainability and library review](docs/LEAN_CODE_REVIEW.md)

The separate historical bridge to Rodeo's earlier implementation is preserved in `proofs/bindings/integration/`.

## Verification and tests

With the Clojure CLI, a JDK, and Elan installed, run the unified verification suite from the repository root:

```sh
bin/check
```

To run an individual gate, use its command below.

```sh
proofs/bindings/core/check --mutations   # Kernel AST reflection, JAR check, core tests, mutations
proofs/bindings/host/check               # CordisHost Lean proofs, AxiomAudit, differential conformance
clojure -Srepro -M:test                  # Core kernel unit tests
clojure -Srepro -M:host-test             # Application host test suite
(cd proofs && lake build Cordis CordisRuntime.JournalExample CordisHost)
```

### Verification boundary

- **`cordis.core` (kernel)**: Source-reflected into Lean (`--trust=0 -DautoImplicit=false -DwarningAsError=true`), proved equivalent to the mechanized calculus, verified for packaged JAR identity, and checked against deliberate mutations. Trusts the closed-subset source translator and Clojure/JVM semantics documented in [docs/CORE.md](docs/CORE.md).
- **`cordis.registry` (application host)**: Modeled and proved in `proofs/CordisHost/` (zero `sorry`, standard Lean axioms only) across dynamic program GC (linked into `CordisClojure` via `ProgramGC.lean`), slot algebra, descriptor compilation, reload probing, lifecycle/rollback, and quiescence, and checked against the live Clojure implementation by the executable differential conformance suite (`proofs/bindings/host/check`).

## License & provenance

The formalization reuses proof dependencies from [Rodeo Harness](https://github.com/linusmixson/rodeo-harness), revision `b0c3737d3865824daad654a0b010eecacb949dae`. See [LICENSE](LICENSE).
