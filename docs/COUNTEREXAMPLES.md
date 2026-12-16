# Counterexamples and repaired statements

| Lemma | PDF page | Lean result | Coverage |
| --- | ---: | --- | --- |
| 32 | 23 | [`lemma32_fixed`, `lemma32_coarsest`, `lemma32_fixed_refuted`](../proofs/Cordis/Results/Context.lean) | Fixed-word tests give the coarsest equivalence respected by each fixed test letter. The stronger claim that separately captured inverses are related as functions fails for those tests. |
| 35 | 24 | [`lemma35_proved`, `lemma35_maps_respect`, `lemma35_iterators_respect`](../proofs/Cordis/Results/Context.lean) | Proved for functions and recursive iterators. |
| 38 | 25 | [unrestricted counterexample](../proofs/Cordis/Results/Counterexamples.lean) and [respecting recovery](../proofs/Cordis/Results/Context.lean) | An unrestricted accumulator can distinguish observationally equivalent states. The recovery results hold for respecting accumulators, including the reachable ones. |
| 39 | 25–26 | [`lemma39_partial`, `lemma39_fixed_refuted`](../proofs/Cordis/Results/Context.lean) | Proved for partial operations with exact recovery and operation respect. Fixed-word tests alone admit a single-stage counterexample to iterator respect. |
| 41 | 27 | [`lemma41_proved`](../proofs/Cordis/Results/Context.lean) | Both clauses proved. |
| 57 | 38–39 | [`lemma57_counterexample`](../proofs/Cordis/Results/Counterexamples.lean), [`lemma57_scoped`](../proofs/Cordis/Repairs/MediatedRoutes.lean) | A permitted instantiation can select observationally different continuations on different draws. The repair derives admission for every successful native calculation with compatible input. It checks forward confinement, partial inverse comparison, and recovery at the derived scopes. |
| 59 | 40–41 | [`lemma59_typed`, `lemma59_episode_constancy`, `lemma59_extensional_counterexample`](../proofs/Cordis/TypedRegistryFrame.lean) | The Table 1 frame properties and constancy throughout an episode are proved. Only Unload selects an accumulator. Literal equality of maps also occurs at a unit Finish, where the selected iterator and the stored accumulator both act as the identity. |
| 60 | 41–42 | [`lemma60_counterexample`](../proofs/Cordis/Results/Counterexamples.lean), [`lemma60_scoped`](../proofs/Cordis/Repairs/ScopedEquation54.lean) | The literal Equation (54) relates inputs whose same-labeled Finish steps have different registry domains. The repair derives both directions of scoped comparison with matching guards and birth-stamped captures. |
| 61 | 42 | [`lemma61_counterexample`](../proofs/Cordis/Results/Counterexamples.lean), [`lemma61_scoped`, `step_equivariant_same`](../proofs/Cordis/Repairs/Lemma61.lean) | The displayed renaming leaves the old name in a captured retirement inverse. The repair transports the capture and requires agreement of the fixed program on renamed child outcomes. |
| 62 | 42 | [`lemma62_counterexample`](../proofs/Cordis/Results/Counterexamples.lean), [`event_erase`](../proofs/Cordis/Repairs/Vestigial.lean), [`event_restore_iff`](../proofs/Cordis/Repairs/VestigialRestore.lean) | Erasing a vestigial child enables removal of its parent. The repaired forward simulation preserves tables. Restoring the leaf requires the original allocation and parent-removal guards. |
| 66 | 44 | [`lemma66_indexed_counterexample`](../proofs/Cordis/Results/Counterexamples.lean), [`lemma66_scoped`](../proofs/Cordis/Repairs/Lemma66.lean) | A foreign birth changes the child component selected by a later birth. The repair checks the actual selected reservations and the saved retirement stamps for the partial compositions, and compares the complete yields on admitted probes. |
| 67 | 45 | [native clauses](../proofs/Cordis/Results/TypedRules.lean), [guarded clauses and strict counterexample](../proofs/Cordis/Repairs/EntangledCleanupBoundary.lean) | The identity clauses and the observational table square hold on guarded histories, including reused child names. The square uses the paper’s missing-binding identity convention. Requiring strict execution of both orders fails on a six-step guarded history. |
| 75 | 51–52 | [support recursion and counterexamples](../proofs/Cordis/Results/Support.lean), [`typed_support_consultations_of_uninstalled`](../proofs/Cordis/Repairs/SupportLinearization.lean) | Binding-producing traces can cycle in the full relation. With root-only provenance, well-founded recursion requires acyclicity only for declared provider edges between uninstalled names whose consumer is live. The original support equation has a unique solution under that condition. |
| 77 | 52 | [`lemma77_typed_of_uninstalled`](../proofs/Cordis/TypedRegistrySupport.lean), [`typed_active_linearization`](../proofs/Cordis/Repairs/SupportLinearization.lean), [displayed-rule counterexample](../proofs/Cordis/Results/TypedSupportCounterexample.lean) | At quiescence with total provisions, root-only insertion and the restricted acyclicity condition from Lemma 75 yield unique support equal to the active set. The displayed rule permits an externally inserted child to stay active under a retired parent, which excludes the child from support. |
| 78 | 52–53 | [`lemma78_typed_adjacent_activation`](../proofs/Cordis/Results/TypedTransposition.lean), [guarded command exchanges](../proofs/Cordis/Repairs/GuardedOpenExchange.lean), [counterexamples](../proofs/Cordis/Results/SupportTransposition.lean) | The guarded activation and orchestration exchanges retain command payloads and the checked endpoints under their respective interference and reservation conditions. The proofs derive target provenance from the actual history. |
| 79 | 53–54 | [`lemma79_counterexample`](../proofs/Cordis/Results/Support.lean), [`lemma79_guarded`](../proofs/Cordis/Repairs/GuardedEpisodeExcision.lean) | The repair excises the opening Begin with the closing episode, preserves the necessary removal guards, and follows surviving commands by birth stamp through raw-name reuse. |

The outstanding concerns were rechecked against rendered pages of the
original PDF, including Definitions 33–37 (pp. 24–25), 48–56 (pp. 31–38),
58 (p. 39), 74 and 76 (pp. 51–52), and Theorem 80 (p. 54). The source SHA-256 is
`390775dbc9debdcf2ed1b076eed013387ca057630be3cb594617b2b742e48cf0`.
The new explicit examples are part of the main build and its axiom audit.

**Theorem 80(1): an impossible ordering requirement.**
[CanonicalOrderCounterexample](../proofs/Cordis/Results/CanonicalOrderCounterexample.lean)
constructs the following history from the empty registry. Every component has
empty dependencies and empty provisions. P's sole stage instantiates a unit
child C; Q and C have terminal unit programs.

| Step | Rule | Result |
| ---: | --- | --- |
| 1 | O-Insert P | P is a fresh inactive root. |
| 2 | L-Begin P | P starts activation. |
| 3 | L-Finish P | P instantiates C and becomes active. C is inactive. |
| 4 | O-Retire C | C becomes retired while remaining inactive. |
| 5 | O-Insert Q | Q is a fresh inactive root. |
| 6 | L-Begin Q | Q starts activation. |
| 7 | L-Finish Q | Q becomes active. |

O-Retire requires only presence (p. 34); it need not wait for C to activate.
The endpoint is quiescent: P and Q are active with no unmet dependencies,
and C is inactive and retired. Provision totality is vacuous for all
activations because there are no keys. The support relation is well founded,
the support set is exactly {P,Q}, and no episode closes. The Lean file checks
these facts, all seven actual transitions, finite rooted well-formed states,
and global witnesses implementing the unit and birth programs. No program
branches on an allocated name, and no name is reused.

Theorem 80 requires all orchestration commands to retain their original order,
so Retire C must precede Insert Q. It also requires commands at externally
inserted fibers to precede every lifecycle step, so Insert Q must precede
the lifecycle birth of C. Legality requires C's birth before Retire C. Thus

```
birth C < Retire C < Insert Q < birth C.
```

`no_canonical_replay` proves the contradiction for every finite legal replay,
even without requiring the same endpoint or insertion payloads. This is
stronger than rejecting one attempted permutation. Its necessary condition
`SameExternalOrder` explicitly records all three command labels and actors,
their order, and the absence of additional orchestration commands.

A small plausible amendment is to preserve the relative order of the root
commands, while allowing commands on instantiated children to move relative
to root commands subject to existence and other rule premises. For this
example, insert Q immediately after inserting P, then perform P's episode,
retire C, and perform Q's episode. `reorderedTrace` checks that sequence and
proves it reaches the identical endpoint with both root insertions first.
This repairs this example; it does not prove the amended theorem for every
history. The result refutes the literal canonical-order clause, and does not
by itself refute the intended confluence conclusion.

**Theorem 80(2) with raw child names.**
[ChildCommandConfluence](../proofs/Cordis/Repairs/ChildCommandConfluence.lean)
checks two executions of the same root insertions and `Retire(2), Remove(2)`.
Each root creates one child, and each child provides its own key. The first
root to finish draws name 2, and its child is retired and removed before
activation. The second root draws name 3, and its child activates. Reversing
which root finishes first changes the key present at quiescence. Both
executions have contiguous episodes in support order. No name permutation
or erasure of removable vestiges changes the resulting table difference.
The repaired theorem compares child-directed commands by the births they
target in the surviving instantiation trees. Matching historical addresses
can still retain different commands after episode deletion. The stronger
surviving-input comparison suffices for endpoint confluence.

**Global provision witnesses: a conditional semantic contradiction.**
[GlobalProvisionContradiction](../proofs/Cordis/Results/GlobalProvisionContradiction.lean)
uses one key k and two registry inputs:

| Input | Sole fiber n | Its table |
| --- | --- | --- |
| X | Provider declaring p={k}, ready to provision k | Empty |
| Y | Unit component declaring p=empty | Empty |

Their projections at {k} are identical under Definition 51: both contain
no bindings. Definition 33 observes binding presence, so a witnessed forward
map must send X and Y to outputs that agree on whether k is bound.

Suppose the provider's head is a witnessed map on one global Gamma containing
both inputs. Its actual action on X installs k. On Y, global confinement
(Definition 55) prevents it from adding another fiber or changing n's component
declaration. If outputs obey the stated ownership invariant
dom(sigma_n) subset p_n (p. 33), the output on Y must still have empty tables.
The outputs therefore disagree on the presence of k, contradicting witness
respect (Definitions 34 and 37).

`no_global_provision` proves that implication with the shared-domain,
ownership, confinement, actual-action, and witness assumptions exposed
separately. `provision_lands` checks the actual provision primitive; the
insertion and Begin lemmas establish its rule-level source. These operational
checks do not assert the very global semantic witness proved impossible.

The PDF really does use global maps and quantification, including the
all-state interpretation in Definition 58. Nevertheless, this result must
not be described as a contradiction under every reasonable interpretation.
A domain restricted to the actor's fixed component excludes Y and avoids
this example. That is a plausible intended interpretation. It needs an
explicit domain convention and corresponding proofs that the replay and
comparison arguments use compatible domains. Those repairs are not proved
by this counterexample.

