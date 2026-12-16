# Lean maintainability and library review

Reviewed 2026-11-17 against pinned Lean 4.24.0. This is a targeted review of
foundations, renaming, guarded alignment, normalization, imports and proof
infrastructure, rather than a line-by-line audit of every proof.

The `Cordis` tree has 261 modules and 75,594 lines before this pass. Its main
opportunities are reusable transport lemmas and a smaller public proof API.
Adding a large mathematics dependency is not required for the first gains.

## Applied, with unchanged theorem statements

- `Cordis/Repairs/GuardedCommandAlignment.lean`, `filterMap_lengths` now uses
  core `List.length_filterMap_eq_countP` and `List.countP_congr`. This replaces
  list induction and four option cases with two lines. Both library lemmas
  are present in the pinned toolchain.
- `Cordis/Renaming.lean`, `registry_identity` now uses `Option.map_id` and
  structure eta reduction. It removes the nested fiber/parent case analysis
  and intermediate restoration equality. The phase and inverse reasoning
  remains explicit.

Both replacements were first checked as standalone examples. No definitions,
public signatures, hypotheses, imports or toolchain versions were changed.

## Recommended next work

| Priority | Location | Improvement | Boundary |
| --- | --- | --- | --- |
| High | `Renaming.lean`, `Repairs/FreshNameTransport.lean`, `Repairs/GuardedNameExtension.lean` | Extract small identity/composition lemmas at inverse, phase and fiber levels, then reuse them in registry proofs. | Give `simp` one consistent direction. Name extension is an embedding, so its transport cannot simply be replaced by a bijection. |
| High | `Repairs/GuardedCanonicalSchedule.lean` | Make `normalize_to_canonical_schedule` the documented default entry point. Turn older compatible normalization interfaces into projection wrappers where their conclusions follow from it. | Preserve theorem signatures for clients. Do not remove the spare-name alignment machinery: `GuardedNameExtension.compare_open_endpoints_addressed` still calls it, and the original-name proof builds on that comparison. |
| Medium | Guarded alignment and endpoint results | Introduce small named certificate structures for long existential/conjunction results. Replace brittle positional tuple destructuring with named projections. | Keep paper-facing compatibility theorems. Separate certificates only where the same data travels through several proofs. A wholesale signature migration would be expensive. |
| Medium | Repeated typed operation assumptions | Bundle recovery, respect and commutative-key contracts where they always travel together. | Do not make contracts implicit typeclass assumptions everywhere. The paper audit needs their presence to remain visible, and some theorems need only a strict subset. |
| Medium | 52 modules with file-wide `unusedSectionVars` suppression | Narrow variable sections or use `omit` at individual declarations, then remove suppressions incrementally. | The warning suppression is not a soundness problem. Check generated theorem signatures before changing implicit parameters. |
| Low | `Cordis.lean` | Group imports by paper result, repairs and examples, or introduce small umbrella modules. | 50 of 69 imports are transitively supplied, but explicit imports also document public coverage. Removing them does not remove their transitive dependencies or demonstrate a build-time improvement. Keep the axiom audit's coverage intact. |

The two largest repair modules reviewed are `GuardedNameExtension.lean`
(1,593 lines) and `GuardedIncarnationRedraw.lean` (1,469 lines). Splitting them
at existing namespace/semantic boundaries could improve navigation. It should
follow identification of reusable APIs, rather than splitting merely by size.
No compile-time speedup has been measured in this pass.

## Existing library equivalents

| Local construct | Existing facility | Recommendation |
| --- | --- | --- |
| `Iterators.OptionRel` | Core `Option.Rel` in Lean 4.24.0 | Retain the current representation for now. The local relation reduces definitionally to the payload proposition, `True` or `False`; core uses an inductive proposition. Eighty-eight Cordis modules mention `OptionRel`, so replacement is not a drop-in abbreviation. Add an equivalence bridge only when a concrete library consumer needs it. |
| `Renaming.Permutation` | Mathlib `Equiv.Perm` | A genuine structural match, with standard inverse and composition APIs. Worth migrating if Mathlib is adopted for broader reasons. Twenty-seven modules mention `Permutation`; account for API and simplifier changes. [Library documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Logic/Equiv/Defs.html) |
| `ObservationLifting.ListRelated` | Mathlib `List.Forall₂` | A close match, including a reusable relation-lifting API. The local definition is only three lines, so this alone is weak justification for adding Mathlib. [Library documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/List/Forall2.html) |
| Generated relational paths | Core relation closures, extended by Mathlib `Relation` | Consider only for plain closure relations. `ScheduleAlignmentPath` carries semantic preservation evidence and multiple kinds of certified transformations; replacing it with a generic closure would still require that evidence. [Library documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Logic/Relation.html) |

The Mathlib references above describe the current published API. A migration
would require selecting and testing a revision compatible with the project's
toolchain. This review did not install Mathlib or certify such a migration.

Lean's newer releases provide additional premise-search assistance. For example,
[Lean 4.26's release notes](https://lean-lang.org/doc/reference/latest/releases/v4.26.0/)
describe suggestion support for `grind` and `simp`. Those facilities should not
be assumed available in this project's 4.24.0 pin. A toolchain upgrade should
be evaluated separately, together with the implementation package, whose
integration checker explicitly requires matching toolchain versions.

## Changes to avoid

- Replacing semantic case analysis with broad automation solely to shorten
  scripts. Explicit rule cases help reviewers correlate the proof to the paper.
- Deleting intermediate spare-name results just because the final theorem
  has no capacity premise. They remain part of its dependency graph.
- Treating native, guarded and scoped semantics as duplicate models. Their
  different domains and cleanup behavior are material to the repairs.
- Broadly adding simplifier attributes without checking downstream behavior.
- Adding Mathlib solely to replace a handful of small foundational definitions.

The recommended order is local library reuse, reusable transport lemmas,
normalization wrappers, then certificate structures. Keep the current
paper-correspondence index and axiom audit as acceptance checks throughout.

## Validation

`lake build Cordis CordisRuntime.JournalExample cordis-check` passed all 478
jobs after both edits. The main audit checked 14,643 declarations, including
8,294 theorem declarations, with only the three permitted standard axioms.
The runtime audits passed too. The separate implementation bridge was not
rerun for these proof-body-only changes.


## Implemented follow-up

The subsequent refactor implements the focused recommendations while retaining
Lean 4.24.0 and the existing library dependencies.

- Extracted inverse, phase and fiber identity/composition laws in `Renaming`.
  Registry identity/composition now reuse those laws. Composition laws remain
  explicit rewrites, with identity simplification oriented toward smaller terms.
- Added the involution law for permutation inversion and factored the typed
  outcome inversion law out of `FreshNameTransport`. Outcome injectivity and
  program continuation transport share it.
- Added `NormalizationCertificate` and explicit `OperationContracts`, and
  migrated runtime normalization and the implementation normalization bridge
  to named fields. The existing existential theorem remains available.
- Converted redraw, birth-slot supply, release supply, root-only and
  no-removal normalization interfaces into projections of the general
  certificate. The bounded-name interface already delegates to the birth-slot
  wrapper. All retain their public signatures and named arguments.
- Retained the least-reachable theorem's independent proof because its
  signature does not require child-continuation stability. Retained the
  lower-level spare-name alignment dependency and its explicit supply proofs.
- Removed the file-wide unused-section-variable suppression in `Renaming`
  and omitted unnecessary instances on affected helpers, including downstream
  typed and guarded transport helpers. The other legacy suppressions remain
  outside this focused transport refactor.
- Grouped the main umbrella imports with semantic headings, without removing
  audit coverage. Refreshed the paper index's declaration line links.

The embedding in `GuardedNameExtension` is deliberately retained as a separate
construction. It is not a bijection. Large-module splitting and a repository-wide
signature migration remain optional organizational work, rather than required
parts of this focused refactor.


Follow-up validation: the full 478-job build passed. The main axiom audit
checked 14,685 declarations and 8,314 theorem declarations using only the
permitted standard axioms. The runtime journal examples also passed, and all
42 declaration links in the paper correspondence were refreshed and verified.

The separate implementation bridge check also passed with `--trust=0` via
`proofs/bindings/integration/check ../rodeo-harness/formal`, including
the rebuilt renamed companion and the certificate-based bridge proof.
