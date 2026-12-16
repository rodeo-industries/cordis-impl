# Paper-to-Lean correspondence

Final source correlation, 2026-11-17. Page numbers are the printed PDF pages.
Source: `2608.25512v1.pdf`, SHA-256
`390775dbc9debdcf2ed1b076eed013387ca057630be3cb594617b2b742e48cf0`.

This index covers all 16 numbered **lemmas** in v1 and the two clauses of
Theorem 80 pursued in the repair work. It does not assert a separate complete
inventory of every numbered theorem, corollary, definition or equation in the
paper. Supporting results enter through the lemmas’ proof dependencies.

“Coverage” includes counterexamples and explicitly amended statements. It is
not a claim that all literal v1 statements are true. The Lean theorem types
are authoritative for quantifiers and assumptions. [REPAIRS.md](REPAIRS.md)
records the source evidence and justification of the amendments, and the
[counterexample inventory](COUNTEREXAMPLES.md) links the corresponding counterexamples.

| Paper claim | Pages | Checked entry points | Correspondence and boundary |
| --- | --- | --- | --- |
| 32 | 23 | [`lemma32_fixed`](../proofs/Cordis/Results/Context.lean#L24), [`lemma32_coarsest`](../proofs/Cordis/Results/Context.lean#L35), [`lemma32_fixed_refuted`](../proofs/Cordis/Results/Context.lean#L149) | Equivalence and coarseness of fixed-word tests. Full cross-input agreement of separately captured inverses needs operation respect, which the tests alone do not imply. |
| 35 | 24 | [`lemma35_proved`](../proofs/Cordis/Results/Context.lean#L227), [`lemma35_maps_respect`](../proofs/Cordis/Results/Context.lean#L234), [`lemma35_iterators_respect`](../proofs/Cordis/Results/Context.lean#L243) | Symmetry, transitivity, and self-respect of related maps and iterators. Direct correspondence to the stated partial-equivalence claim. |
| 38 | 25 | [`lemma38_tracked_sequence`](../proofs/Cordis/Results/Context.lean#L294), [`lemma38_lift`](../proofs/Cordis/Results/Context.lean#L311), [`lemma38_reachable_sound`](../proofs/Cordis/Results/Context.lean#L327), [`lemma38_lifo_states`](../proofs/Cordis/Results/Context.lean#L361) | Tracks observational recovery, lifting, reachable accumulator respect, and LIFO states. The blanket substitution claim is restricted to respecting accumulators. The lifted witness has the additional condition exposed by lemma38_lift. |
| 39 | 25–26 | [`lemma39_partial`](../proofs/Cordis/Results/Context.lean#L62), [`lemma39_fixed_refuted`](../proofs/Cordis/Results/Context.lean#L194) | Witnessed partial mediated iterator, with exact primitive recovery, explicit operation respect and reachable-head key support. The fixed-word observation alone fails even for a single stage. |
| 41 | 27 | [`lemma41_generated_commute`](../proofs/Cordis/Results/Context.lean#L377), [`lemma41_diamond_subset`](../proofs/Cordis/Results/Context.lean#L399), [`lemma41_proved`](../proofs/Cordis/Results/Context.lean#L419) | Clause 1 closes generator commutation under composition. Clause 2 contains the composite effect monoid in the union-generated monoid. |
| 57 | 38–39 | [`lemma57_scoped`](../proofs/Cordis/Repairs/MediatedRoutes.lean#L178) | Confinement, successful-execution comparison including partial inverses, and observational recovery for the admitted finite mediated grammar. Compatible component-indexed scopes replace the problematic global state domain. Admission of actual successful native runs is proved in the same module. |
| 59 | 40–41 | [`lemma59_typed`](../proofs/Cordis/TypedRegistryFrame.lean#L69), [`lemma59_episode_constancy`](../proofs/Cordis/TypedRegistryFrame.lean#L190), [`lemma59_extensional_counterexample`](../proofs/Cordis/TypedRegistryFrame.lean#L289) | All five frame clauses and episode view constancy. Clause 3 means selection of an accumulator by Unload. Literal extensional equality with an accumulator does not characterize Unload. Field constancy concerns a resident incarnation, not successive occupants of a reused name. |
| 60 | 41–42 | [`lemma60_scoped`](../proofs/Cordis/Repairs/ScopedEquation54.lean#L209) | Both directions of guarded step comparison under repaired Equation (54), matching control/code, guards, birth captures and admitted new entries. This is a scoped replacement of the literal whole-state equivalence claim. |
| 61 | 42 | [`lemma61_scoped`](../proofs/Cordis/Repairs/Lemma61.lean#L136), [`step_equivariant_same`](../proofs/Cordis/Repairs/Lemma61.lean#L126) | Registry domain, compatible probes, well-formedness and all nine rules transport with the renamed program. The fixed-program theorem additionally assumes ChildBranches. Captured child names must also be transported. |
| 62 | 42 | [`event_erase`](../proofs/Cordis/Repairs/Vestigial.lean#L288), [`event_restore_iff`](../proofs/Cordis/Repairs/VestigialRestore.lean#L200) | Forward vestige erasure and the guarded reverse criterion. Restoration must check allocation and parent removal. The paper’s two allocation exceptions do not cover all reverse obstructions. |
| 66 | 44 | [`lemma66_scoped`](../proofs/Cordis/Repairs/Lemma66.lean#L164) | Historical pairs inherit their grammar from actual births. Separated pairs have scoped commutation and yield comparison, overlapping pairs use commutative-key laws. The scoped predicates retain selected reservation and intermediate-admission checks, so this is not unconditional independence of arbitrary allocations. |
| 67 | 45 | [`lemma67_on_trace`](../proofs/Cordis/Results/TypedRules.lean#L353), [`guarded_identity_cases`](../proofs/Cordis/Repairs/EntangledCleanupBoundary.lean#L46), [`freeze_identity_of_control`](../proofs/Cordis/Repairs/EntangledCleanupBoundary.lean#L93), [`guarded_clause_two`](../proofs/Cordis/Repairs/EntangledCleanupBoundary.lean#L277), [`strict_square_fails`](../proofs/Cordis/Repairs/EntangledCleanupBoundary.lean#L354) | Native three-clause theorem with explicit domain closure. Guarded clauses 1 and 3 identify control-only rules and hence identity maps. Clause 2 compares tables for the actual selected application with missing-binding identity completion. Strict success of both counterfactual orders is false. |
| 75 | 51–52 | [`lemma75_consulted_edges_wellFounded_of_uninstalled`](../proofs/Cordis/Results/Support.lean#L196), [`lemma75_typed_unique_of_uninstalled`](../proofs/Cordis/TypedRegistrySupport.lean#L216) | Well-founded recursion on consulted edges and unique solution of the support equation under rooted provenance and restricted acyclicity. Full parent/provider union well-foundedness is not claimed for arbitrary binding-producing histories. |
| 77 | 52 | [`lemma77_typed_of_uninstalled`](../proofs/Cordis/TypedRegistrySupport.lean#L266), [`typed_active_linearization`](../proofs/Cordis/Repairs/SupportLinearization.lean#L336) | At quiescence, provision totality plus rooted provenance and restricted acyclicity identifies support with the active fibers and gives their linearization. |
| 78 | 52–53 | [`lemma78_typed_adjacent_activation`](../proofs/Cordis/Results/TypedTransposition.lean#L160), [`lemma78_typed_adjacent_orchestration`](../proofs/Cordis/Results/TypedTransposition.lean#L199), [`Trace.command_crosses_activation_iff`](../proofs/Cordis/Repairs/GuardedOpenExchange.lean#L372) | Activation and orchestration exchanges retain their explicit interference, applicability and reservation premises. Guarded command transport derives target provenance from history. The final schedule comparison uses certified replay and observation, with the relation stated by each theorem. |
| 79 | 53–54 | [`lemma79_guarded`](../proofs/Cordis/Repairs/GuardedEpisodeExcision.lean#L192) | Selects an excisable closing episode in a quiet history. The underlying excise_closed_episode proves deletion for an episode satisfying its maximality premise. Deletion includes the opening Begin at b−1 and tracks child incarnations through reuse, rather than deleting every later use of a raw name. |
| 80(1) | 54 | [`canonical_path_in_original_names`](../proofs/Cordis/Repairs/GuardedCanonicalSchedule.lean#L1045), [`normalize_to_canonical_schedule`](../proofs/Cordis/Repairs/GuardedCanonicalSchedule.lean#L1063) | Amended canonical addressed order, retained-event provenance, exact root word, endpoint agreement and certified path within the original name type. Canonical does not mean the impossible literal ordering or universally contiguous episodes. |
| 80(2) | 54 | [`compare_surviving_endpoints`](../proofs/Cordis/Repairs/GuardedConfluence.lean#L267), [`EndpointAgreement.tables`](../proofs/Cordis/Repairs/GuardedConfluence.lean#L305) | Endpoint agreement after permitted vestige erasures and renaming, with the resulting table observation. Requires equal surviving addressed command input and typed operation/continuation contracts. Equality of raw commands, or historical addresses before deletion alone, is insufficient. |

## How to read the proof layers

Definitions 29–41 are represented by the coeffect, observation and iterator
modules, with the indexed Section 3 results in `Results/Context.lean`.
Definitions 48–58 and the nine rules are represented by the typed registry,
its encoding and frozen applications. The guarded repair additionally records
birth and retirement-capture stamps. Those stamps identify the incarnation an
inverse may retire after a raw name has been reused.

The scoped repair replaces global counterfactual evaluation with admitted
component-compatible probes. Successful native execution supplies admission
and stored-inverse provenance. Typed recovery, operation respect,
commutative-key laws and continuation stability remain explicit contracts.
They must be established for any concrete operation language using the result.

Support recursion, adjacent exchanges, episode excision and addressed schedule
alignment lead to the amended canonical and endpoint theorems. The final
endpoint relation permits justified vestige erasure and renaming, and provides
a table-observation consequence. It must not be silently substituted for
literal equality of registries or the unamended global Equation (54).

## Final-pass checks

The source statement inventory was independently extracted from the PDF.
Complete relevant statement text was checked, including all five Lemma 59
clauses across its page break. Rendered pages 42, 45 and 54 were also inspected
for the renaming definition, the missing-binding convention immediately before
Lemma 67, and both Theorem 80 clauses. Every linked declaration above was
located in the Lean source and its entry-point statement reviewed.

The existing counterexamples remain part of the formalization. This pass
clarifies the correspondence and does not alter the calculus or proof terms.
The runtime and implementation bridge are downstream applications with their
own interpretation obligations, documented in [integration/README.md](../proofs/bindings/integration/README.md).
A mathematical schedule certificate does not itself prove host execution of
the reordered schedule.
