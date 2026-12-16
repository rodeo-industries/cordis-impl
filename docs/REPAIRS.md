# Accepted interpretation and repair work

The user approved pursuing the following reading after the PDF audit. This is
a reconstruction of the intended mathematics, not a claim that the printed
statements already contain all the needed qualifications. Keep the original
statements and counterexamples, and label repaired results separately.

Source: `2608.25512v1.pdf`, SHA-256
`390775dbc9debdcf2ed1b076eed013387ca057630be3cb594617b2b742e48cf0`.
Page numbers are printed PDF pages. The cited passages were inspected visually.

## Component-compatible witnesses

Interpret an effect relative to its particular fiber, bound component and
declared interface. Other fibers, table values and lifecycle phases remain
variable. Restrict the inputs of that effect's observational comparison to
compatible states; do not add control fields to the observable coeffect table.
Retain the actual preconditions of primitive operations and captured inverses.

Evidence for this interpretation:

- Definition 56 (p. 38) indexes the stage grammar by the acting fiber and
  uses its declared dependencies and provisions.
- Algorithm 4, line 9 (p. 62) binds the component and configuration to the
  particular `fiber.ctx` in `fiber.apply`.
- Definitions 19–20 (p. 17) already give provision and restriction partial
  domains and discuss a Maybe interpretation explicitly.
- Definition 31 and the following respect condition (p. 23) require related
  inputs to agree in definedness. Merely making the old global map partial
  therefore does NOT repair the provider-versus-unit example: success on one
  and failure on the other still violates respect. Compatibility must restrict
  the compared inputs themselves.

There is contrary literal evidence: Definitions 37 and 58 (pp. 25, 39) use
global maps, and Definition 58 explicitly evaluates them at every state.
Changing that scope is an acknowledged amendment. The intended restriction
must be justified at each use in composition, rollback, comparison and replay;
it cannot be assumed as the conclusion of one of those proofs.

The original contradiction remains in
`Cordis/Results/GlobalProvisionContradiction.lean`. The repair must demonstrate
a genuine binding-producing witnessed provision, its actual restriction
inverse, domain closure, preservation of the table-only observation, and
agreement with the registry transition rules. Excluding the old probe alone
is insufficient evidence of a repair.

## Causal ordering of orchestration commands

Preserve the order of root commands and necessary causal constraints. Permit
a child command to cross another command only when their legality and endpoint
are proved to be preserved. Child commands must follow the relevant birth.
Do not change the runtime rules or impose a scheduler to rule out the example.

The strongest evidence is the proof of Theorem 80 on p. 54: it moves root
commands to the front while retaining their relative order, then handles child
commands separately after their births. Its stated preservation of the entire
orchestration order is stronger than that described rearrangement. Section
4.3.5 (p. 51) also treats orchestration as input, so arbitrary permutations are
not licensed. The repair needs justified exchanges, not just a weaker list
condition.

The original impossibility proof and one corrected seven-step history remain
in `Cordis/Results/CanonicalOrderCounterexample.lean`. A corrected example is
not yet a general normalization or confluence theorem. In particular, check
insertion conflicts, removal guards, reused names, and the effect of the
episode-deletion lemmas before claiming that all root commands can always be
moved to the front.

## Proof obligations and reporting

1. Prove the component-compatible provision semantics is inhabited and obeys
   the scoped witness, inverse and confinement laws.
2. Derive closure and compatibility needed by actual replays, without using
   the original global empty-table consequence.
3. Prove the allowed command exchanges retain their full payloads and exact
   endpoints, and lift the exchanges to finite legal histories.
4. Revisit the general canonical-form claim using those results. Record any
   further obstruction instead of adding an unexplained hypothesis or
   weakening an observation until a theorem becomes provable.

Only kernel-checked results count as proved. Keep the distinction between a
local repair, a conditional theorem and the complete amended theorem visible.

## Implemented and checked

All the following modules are imported by `Cordis.lean` and covered by its
axiom audit. They use the original registry operations and transition guards.

Validation on 2026-11-16 ran `lake build` (263 jobs) and
`lake env lean --trust=0 Cordis.lean` successfully. The audit covered 13,604 declarations,
including 7,389 theorem declarations, and admitted only `propext`,
`Classical.choice`, and `Quot.sound`. These are dependency counts, not a measure
of how much of the amended paper has been proved. No repair contains `sorry`
or an added axiom.

| Obligation | Checked result |
| --- | --- |
| A nonempty provision on compatible registries | [CompatibleProvision](../proofs/Cordis/Repairs/CompatibleProvision.lean): `provision_witnessed` proves definedness agreement, output respect, cross-input comparison of captured inverse functions, and recovery. `terminal_witnessed` proves the corresponding recursive iterator witness. |
| Actual primitive and inverse | `provision_is_land` retains the native provision landing and selected continuation. `restrict_agrees_undo` matches the native captured restriction wherever the partial inverse is defined. `provision_exact_recovery` recovers the entire input registry. |
| Read/write confinement | `setSlot_frame` and [ProvisionConfinement](../proofs/Cordis/Repairs/ProvisionConfinement.lean) prove unchanged domain/control/foreign entries and that success, failure, and table outputs depend only on permitted tables. |
| Closure in real executions | `step_allowed`/`trace_allowed` derive structural invariants from every native rule. `step_compatible`/`trace_compatible` preserve the fixed component while the actor stays present; no global witness or no-binding consequence is assumed. |
| The old provision probe under the repair | [ProvisionExample](../proofs/Cordis/Repairs/ProvisionExample.lean) installs the original binding, matches its original output, and recovers its input. `unit_probe_excluded` establishes the domain distinction; `partiality_alone_fails` proves why rejecting that probe without restricting comparison would not suffice. |
| Dependency operations and captured provider identity | [BoundOperation](../proofs/Cordis/Repairs/BoundOperation.lean): `operation_witnessed` lifts a scalar observational witness to compatible registries with a fixed bound provider. It checks definedness, outputs, outcomes, and the entire captured inverse on compatible probes. `operation_is_land` and `liftMap_agrees_undo` retain the native operation and its actual saved owner. |
| Operation continuations | [BoundOperationIterators](../proofs/Cordis/Repairs/BoundOperationIterators.lean): `witnessed` covers the recursive, outcome-selected operation-only grammar on one fixed bound key. Its assumptions are scalar respect and exact recovery at that key. This is not the full mixed-key/allocation grammar. |
| A nonempty dependency example | [OperationExample](../proofs/Cordis/Repairs/OperationExample.lean) derives a compatible input from five native steps. Consumer 1 changes provider 0's binding from 10 to 11, its captured inverse restores 10, and its own row stays unchanged. The inverse fails at zero. A two-stage program also has a checked recursive witness. |
| Allocation applicability boundary | [AllocationBoundary](../proofs/Cordis/Repairs/AllocationBoundary.lean): two native reachable, actor-compatible states have identical empty tables. An unrelated empty retired root reserves the child's provision in one. `allocation_not_respecting` refutes definedness respect on that domain; the same fresh draw is available in both, and every draw is blocked by the occupied provision. |
| Local allocation repair | [AllocationDomains](../proofs/Cordis/Repairs/AllocationDomains.lean) proves native birth and its captured retirement between explicit input/output domains, cross-input forward and inverse respect, and table-observational recovery. `recovery_not_registry_equality` records that retirement leaves a record. The recursive mixed composition uses the common scoped interface below. |
| Common semantics for all four heads | [ScopedEffects](../proofs/Cordis/Repairs/ScopedEffects.lean) gives unit, provision, bound operation, and allocation one interface. Each has checked partial definedness agreement, output and captured-inverse respect, own-result observational recovery, and agreement with native landing and undo. |
| Mixed continuations with entry proofs | [ScopedProgram](../proofs/Cordis/Repairs/ScopedProgram.lean): `execute_respects` follows the actual outcome-selected codes through different scopes and keys. `execute_sound` gives native landings and their saved tokens. Each continuation requires a checked link from a successful head result to its next domain. These results compare probes using the same chosen draw at each birth. |
| Confinement of bound operations | [OperationConfinement](../proofs/Cordis/Repairs/OperationConfinement.lean) proves the bound route lies at a declared key and a foreign owner is writable only at a dependency. The forward and captured inverse respect equality of the permitted tables, preserve the registry domain and affect only the routed slot. |
| Reachable mixed calculation and recovery | [ScopedProgramExample](../proofs/Cordis/Repairs/ScopedProgramExample.lean) runs a foreign increment, a child creation, and an own provision at a different key. It gives explicit domain links, reproduces those stages as two native Iter steps and a Finish, and checks that the saved stack restores every original table coordinate while retaining the empty retired child. |
| Fresh-name transport for Lemmas 61 and 66 | [FreshNameTransport](../proofs/Cordis/Repairs/FreshNameTransport.lean) transports typed landings, captured names, component payloads, and table observation. `paired_birth_iff` characterizes when the same program selects the same next code on the alternate draw. `landings_transport` keeps the selected codes throughout the actual mixed sequence by transporting the program. The mixed example uses draws 2 and 3 from the same initial state and checks that the unchanged program ends early on 3. |
| Repaired Lemma 61 | [Lemma61](../proofs/Cordis/Repairs/Lemma61.lean) proves equivalence of finite rooted registry admission, component-compatible probe admission, well-formedness, and every labeled rule under the name action. Its fixed-program rule theorem requires branch agreement only for instantiation instructions. [GuardedRenaming](../proofs/Cordis/Repairs/GuardedRenaming.lean) gives both step directions and transport of whole guarded histories, including the birth stamps and the incarnation-checked unload. |
| Pairwise allocation guards for Lemma 66 | [PairwiseAllocation](../proofs/Cordis/Repairs/PairwiseAllocation.lean): after a successful foreign landing, the old allocation guard gains exactly a distinct-name check and a check for overlapping child provision declarations if that landing allocates. Two separately legal allocations at chosen names admit a literal primitive diamond exactly when those two checks pass. The same guard analysis characterizes when redrawing can help. An incarnation-checked saved inverse preserves the entire allocation guard. Under the per-birth checks, generated partial foreign words preserve the selected capture, continuation, and child component together. |
| Pairwise definedness counterexample | [PairwiseAllocationExample](../proofs/Cordis/Repairs/PairwiseAllocationExample.lean) reaches two parents with empty interfaces and constant continuations. Each native iteration can allocate in the shared source, and each reserves the same child provision key at a different name. Either birth preserves every table coordinate and disables the other allocation for every draw. `unguarded_forward_changes_allocating_yield` refutes preservation of the native partial yield under the first parent's forward application. |
| Pairwise ordinary yields for Lemma 66 | [DependentCoeffectExchange](../proofs/Cordis/DependentCoeffectExchange.lean) derives preservation of local call success, exact typed outcomes and captured partial inverse observation under a successful word of coeffect forwards and actual captures at one key. [PairwiseOperations](../proofs/Cordis/Repairs/PairwiseOperations.lean) projects each native foreign landing at a separated actor onto an existing local route. It derives the same behavior for both defined and undefined operation yields and constructs a native reevaluation with the same continuation on success. At a shared slot it also handles a defined application of an inverse from an earlier native landing. An enabled provision retains its guard and exact yield after any successful landing at another actor. |
| Pairwise forward commutation for Lemma 66 | [PairwiseForward](../proofs/Cordis/Repairs/PairwiseForward.lean) starts with two distinct separated actors and two independently ready native primitives from the same reachable registry. Both orders are legal under the check for the two chosen births. Each order keeps the original draw and continuation and relates the actual partial inverse to the original capture. The final registries have related tables and full control fields. |
| Complete forward calculations for Lemma 66 | [PairwisePrograms](../proofs/Cordis/Repairs/PairwisePrograms.lean) transports a mixed native calculation between structurally related probes, carrying every selected code and actual partial capture. It moves a single foreign primitive through a complete calculation, then reverses the order of two complete independently enabled forward calculations. The compatibility check compares only the actual cross-birth draws and child provisions. The reachable version retains each original row's component at both endpoints and compares the entire captured words. |
| Generated mixed words for Lemmas 41 and 66 | [PartialObservedIteratorIndependence](../proofs/Cordis/PartialObservedIteratorIndependence.lean) lifts both independence clauses from generators to complete partial words. [PairwiseSlots](../proofs/Cordis/Repairs/PairwiseSlots.lean) projects a native forward and inverse word to the actual typed owner and key of each edit. At separated interfaces, both projected compositions agree in definedness on related tables and their successful outputs are related. The theorem uses coeffect commutativity only when two operations touch the same physical slot. |
| Native yields under a foreign mixed word for Lemma 66 | [PairwiseSlots](../proofs/Cordis/Repairs/PairwiseSlots.lean) retains the routed owner and compares the ordinary operation yield after the full word, including a failed callback on a retained binding. A provision retains its empty-slot guard. An allocation at a fixed draw gains exactly the checks against the names and provision declarations installed by the foreign word. For all four primitive kinds, a successful local head then lands with its original continuation and a paired actual partial inverse. |
| Full stamped registry comparison for recorded mixed words | [PairwiseRegistry](../proofs/Cordis/Repairs/PairwiseRegistry.lean) reflects partial table evaluation back to native writes on the retained-owner scope. [PairwiseControl](../proofs/Cordis/Repairs/PairwiseControl.lean) compares actual birth admission and retirement stamp tests. [PairwiseMixed](../proofs/Cordis/Repairs/PairwiseMixed.lean) combines these proofs for finite words of recorded physical edits. Both orders agree on definedness across related probes and yield related whole registries with equal live birth stamps on success. The original independent evaluations derive the ordinary owners' initial presence and every chosen birth's initial vacancy. |
| Native realizations of mixed words | [PairwiseNativeWords](../proofs/Cordis/Repairs/PairwiseNativeWords.lean) records native execution paths and reconstructs both orders of a compatible mixed composition. It compares success in both directions. For each successful reordered stage it checks the native guard, retains the selected continuation and relates the actual typed partial capture. The original paths supply the provider routes and declarations used for admission. |
| Scoped generators for Lemma 66 | [ScopedIteratorGenerators](../proofs/Cordis/Repairs/ScopedIteratorGenerators.lean) records forward generators at reachable heads and inverse generators from actual yields. On a common admitted probe, forward applications and recorded native landings agree on success and the registry result for the fixed route and draw. Saved applications agree on success and the complete table projection, including with incarnation-checked retirement. Moved native yields now compare the actual typed outcomes. The scoped yields select the identical continuation, including its domain and outcome-dependent future draws. Their saved closures agree on compatible inverse probes, and an allocating pair produces the same declared child component in both outputs. Finite words commute when the cross-birth checks hold and both reordered words admit every cut at which they are called. [ScopedProgramExample](../proofs/Cordis/Repairs/ScopedProgramExample.lean) checks that a real dependency capture succeeds on its own output and fails on an admitted zero binding. |
| Scope obstruction at a selected tail | [ScopedProgramExample](../proofs/Cordis/Repairs/ScopedProgramExample.lean) checks that both orders of an ordinary operation and a separated actor's birth reach the same exact native endpoint. The birth takes name 2, which is the selected continuation's fixed draw. The operation's compiled source admits the original probe and excludes the probe after the foreign birth. [ScopedAdmission](../proofs/Cordis/Repairs/ScopedAdmission.lean) identifies the exact test after a successful head with a continuation: admission of the selected tail at the returned registry. |
| Admission across a separated native word | [MediatedAdmission](../proofs/Cordis/Repairs/MediatedAdmission.lean) characterizes a compiled probe by its actual chosen native calculation, including the last cut before a genuine partial failure. [ScopedAdmissionExchange](../proofs/Cordis/Repairs/ScopedAdmissionExchange.lean) derives all needed reservations from the rows added by that calculation. Under compatibility with the actual foreign births, it pushes the foreign word through the selected native prefix and reflects the moved calculation into the same compiled plan. The proof retains provider identities, exact outcomes, later draw choices, and the success or failure of the calculation. A final operation can fail because its slot is empty or its callback rejects the current binding. |
| Compiled generated words and yields for Lemma 66 | [ScopedIteratorObservation](../proofs/Cordis/Repairs/ScopedIteratorObservation.lean) identifies every reachable compiled head with the original grammar and route and draw functions at the actual typed outcome history. [ScopedAdmissionExchange](../proofs/Cordis/Repairs/ScopedAdmissionExchange.lean) derives the acting component at a generator's capture and transfers source admission at each executable reordered prefix. It compares the two partial compositions, including failure of either original word, and derives the check for each executed birth from the selected calculations. Recorded captures at the cut precede later births. A retirement from an earlier birth in its own word uses that birth's name and stamp. The reachable-head comparison checks primitive failure, the whole selected continuation, saved partial maps on table-related probes in the output scope, and actual child payloads. |
| Repaired Lemma 66 over historical pairs | [Lemma66](../proofs/Cordis/Repairs/Lemma66.lean) extracts both entries from their actual guarded histories. For separated pairs it compares the partial compositions on two table-related admitted probes, under the selected reservation and control checks, and proves both directions of reachable yield preservation. The other case gives the original declaration overlap and the commutative-key conclusion. |
| Typed cuts and producing components for saved captures | [GuardedTypedCuts](../proofs/Cordis/Repairs/GuardedTypedCuts.lean) decodes every cut of a guarded history over the encoded program, including incarnation-checked unload. [GuardedHistory](../proofs/Cordis/Repairs/GuardedHistory.lean) derives uninterrupted presence and the original component for an actor's retained capture. The typed capture reconstruction retains its exact original partial token and stamp. |
| Pairwise commutation with saved words for Lemma 66 | [PairwiseReplay](../proofs/Cordis/Repairs/PairwiseReplay.lean) derives both orders of a native operation and a defined earlier capture at the same binding. Selecting two pending occurrences from a single slot history also gives two defined orders. A native allocation commutes exactly with any selected subword of a tracked saved stack. Its immutable payload and next code are retained, and every partial inverse remains in its domain after birth. The old capture stamps cannot match the new incarnation. |
| Scoped comparison with different fresh names | [ScopedNameTransport](../proofs/Cordis/Repairs/ScopedNameTransport.lean) carries the primitive source and target, the saved partial inverse, and every selected continuation domain along one supplied bijection. It derives agreement of definedness, output tables, and the saved inverses on related probes in their respective domains. Whole-iterator execution respects the table observation across the moved plans. The fixed-program version uses agreement under the bijection on child outcomes. |
| Composed scoped inverses | [ScopedRollback](../proofs/Cordis/Repairs/ScopedRollback.lean) keeps the preceding inverse domains through each selected branch. It proves observational recovery, partial-map respect on every admitted pair of probes, and exact execution of the actual native inverse word on successful probes. It also proves the same forward and backward comparison when a bijection pairs the draws. |
| Connection to incarnation-checked cleanup | `evaluate_guarded_replay` compares a successful scoped rollback with the encoded word annotated by birth. The table coordinates agree for all annotations projecting to that word. The entire registries agree when each captured retirement finds its original birth or an absent row. |
| Admission from the native grammar | [MediatedAdmission](../proofs/Cordis/Repairs/MediatedAdmission.lean) constructs a plan from the paper's finite mediated grammar. [ScopedAdmission](../proofs/Cordis/Repairs/ScopedAdmission.lean) synthesizes all forward entry proofs from the actual selected outcomes. The domain accepts exactly the computations through the selected primitive scopes, including a genuine primitive failure. |
| Repaired Lemma 57 | [MediatedRoutes](../proofs/Cordis/Repairs/MediatedRoutes.lean) derives the provider routes and draws for any successful compatible native calculation and admits that calculation to its synthesized scope. `lemma57_scoped` combines the full grammar's confinement, comparison of saved partial maps, and observational recovery. [ScopedConfinement](../proofs/Cordis/Repairs/ScopedConfinement.lean) checks Def. 55 for both directions of ordinary heads and the native birth-and-retirement frame for allocations. |
| General external-command exchange | [CausalCommands](../proofs/Cordis/Repairs/CausalCommands.lean): `command_diamond` covers insert, retire, and remove with their full payloads. It proves the reversed pair and exact endpoint for distinct actors when the second command was already enabled before the first. |
| Exchanges in finite histories | [LegalHistory](../proofs/Cordis/Repairs/LegalHistory.lean): `exchange_commands` and `exchange_activation` work under arbitrary legal prefixes and suffixes. They preserve the root-command subsequence and exact endpoint. `Exec.toRun` embeds every history in the original calculus. |
| Root provenance in actual histories | [HistoryProvenance](../proofs/Cordis/Repairs/HistoryProvenance.lean) derives the root subsequence from native step sources. Only a root insertion can create a root. The subsequence is unique for a fixed event sequence and initial root membership, even with different child draws. Both exchange proofs preserve the derived subsequence and the exact endpoint. |
| Removal and name reuse | [Incarnation](../proofs/Cordis/Repairs/Incarnation.lean) identifies each current fiber by its name and the start of continuous presence. A captured child retirement agrees with native undo throughout that lifetime and acts as identity across an intervening removal. |
| Replay of saved stacks | [IncarnationReplay](../proofs/Cordis/Repairs/IncarnationReplay.lean) tracks exact capture order and birth indices from native executions. A retirement in a replay addresses only its captured incarnation. Presence and every table coordinate agree with the existing replay, and its partial slot correspondence carries over. The reachable reuse example computes the saved parent word from the trace and replays it against the replacement. |
| Replay transport | [ReplayTransport](../proofs/Cordis/Repairs/ReplayTransport.lean) renames all nine labeled rules and the actual tracked stack of a renamed history. For different history indices, `replayAt_transport` proves exact replay transport given renamed cut registries, an injective birth-index correspondence, and paired live births. A renamed native example still leaves the reissued root untouched. |
| Replay through command exchanges | [ExchangeReplay](../proofs/Cordis/Repairs/ExchangeReplay.lean) constructs the exchanged indexed trace for two commands or one activation and a command. At every later cut, actual live births and saved capture indices move with the two events, and corrected replay has the identical result. Moved commands keep their source-derived root classification. Two commands retain their root subsequence if at least one acts on a child. |
| Reachable name reuse | [IncarnationExample](../proofs/Cordis/Repairs/IncarnationExample.lean) installs a root at an earlier child's name while the parent still holds the child's retirement inverse. Its native unload retires the replacement. The birth-indexed retirement preserves the replacement, and no fixed name classifier gives the actual root subsequence for the example. |
| The original ordering example | [CausalOrderExample](../proofs/Cordis/Repairs/CausalOrderExample.lean): `repaired_by_exchanges` moves Insert Q across Retire C, Finish P, and Begin P using the general diamonds. `root_payloads_in_order` retains the two root commands and their actual components. The endpoint is the original `s7`. |
| A substantive ordering guard | [CommandBarrier](../proofs/Cordis/Repairs/CommandBarrier.lean): a native reachable parent has a retired, inactive child declaring k with an empty table. Removing the child permits a new root to declare k. `legal_pair`, `insertion_blocked_before`, and `no_reversed_pair` prove that these distinct-actor commands cannot be exchanged. |
| Repaired Lemma 62 | [VestigialRestore](../proofs/Cordis/Repairs/VestigialRestore.lean) and [Vestigial](../proofs/Cordis/Repairs/Vestigial.lean) prove table observation and forward simulation for other actors under root-only external insertion. The converse holds precisely when restoring the leaf preserves allocation and parent-removal guards, on a disjoint registry. |
| Episode or vestige selection and suffix replay | [EpisodeSelection](../proofs/Cordis/Repairs/EpisodeSelection.lean) removes the opening Begin and selects child commands by the birth of their current incarnation. It preserves root commands and repairs the audited six-step example with its exact endpoint. [VestigialSuffix](../proofs/Cordis/Repairs/VestigialSuffix.lean) prunes any finite set of distinct vestigial children, preserving the actual root subsequence and all endpoint tables. After the original Remove, a later incarnation at the same name stays in the history. |
| Indexed replay after one vestigial child is withdrawn | [VestigialReplay](../proofs/Cordis/Repairs/VestigialReplay.lean) projects the actual native suffix at each original cut and compresses the omitted child commands. Retained steps keep their labels, actors, and exact projected endpoints. Recording the compressed suffix from the projected cut, with the original event indices as stamps, computes the same live births and actual saved words as the cut-by-cut projection. Incarnation-safe replay commutes with the erasure. |
| Repaired support and order of active episodes | [SupportLinearization](../proofs/Cordis/Repairs/SupportLinearization.lean) proves well-founded typed support consultations and uniqueness of the original support equation. At quiescence it derives a finite list of active fibers in transitive parent and provider order. The prefix theorem enables Begin with the original committed view when the earlier providers offer their required bindings. [SupportLinearizationExample](../proofs/Cordis/Repairs/SupportLinearizationExample.lean) checks the support conclusions and the provider-before-consumer order on a native typed trace with a real binding. |
| Order for selecting closing episodes | [EpisodeDependencies](../proofs/Cordis/Repairs/EpisodeDependencies.lean) derives the opening and closing rules and shows that a provider episode strictly encloses a consumer episode with a committed demand. The latest closing Begin has no edge to another closing episode through an actual committed dependency or a captured child birth. |
| Vestiges at the closing boundary | [EpisodeBoundary](../proofs/Cordis/Repairs/EpisodeBoundary.lean) derives the actual birth capture at Iter, Finish, or Divert and carries it to the closing unload. Both native and incarnation-checked discharge retire that child if the original incarnation still lives. Under the maximal closing selection and a quiet endpoint, the child is never installed in that incarnation. The original post-unload child is inactive, empty, and childless, so it meets the suffix theorem's removability and child-provenance premises. |
| Interior rollback probes and guards | [EpisodeRollback](../proofs/Cordis/Repairs/EpisodeRollback.lean) constructs each probe from the actual saved stack, with matching live children erased. It proves the opening endpoint exact, the closing tables unchanged, and foreign slot domains and control fields preserved throughout. [EpisodeReplayGuards](../proofs/Cordis/Repairs/EpisodeReplayGuards.lean) derives the positive targets used by Begin and committed views, the negative Target and Relied guards, legal retained commands with their payloads, and a continuing route for every actual retained operation. Retained Begin, Leave, no-landing Divert, and unit landings reach successive rollback probes exactly. |
| Retained operation and provision replay | [EpisodeOperationReplay](../proofs/Cordis/Repairs/EpisodeOperationReplay.lean) proves native operation and provision landings with the original owner or literal and the original selected continuation. Their Iter, Finish, and Divert endpoints are structurally related to the next probe, including views, codes, and saved inverses. The step-transport theorem continues replay from a related registry under the repaired cross-input operation-respect premise. |
| Retained allocation and command endpoints | [EpisodeRollback](../proofs/Cordis/Repairs/EpisodeRollback.lean) proves exact next-probe endpoints for allocating Iter, Finish, and landed Divert and for Insert, Retire, and Remove with their original payloads. Retained commands also transport from related states with the same source-derived root classification. The deletion filter and rollback mask select exactly the same live incarnation at each interior cut. Commands against a withdrawn child stutter and emit no root command, and the withdrawn child cannot take a lifecycle step. |
| Replay of the full episode interior | [EpisodeOmission](../proofs/Cordis/Repairs/EpisodeOmission.lean) proves exact stuttering for every selected-actor lifecycle step strictly inside the episode. [EpisodeUnload](../proofs/Cordis/Repairs/EpisodeUnload.lean) checks native retained Unload and compares both orders of the actual saved words on the partial domains established by the source history. [EpisodeInterior](../proofs/Cordis/Repairs/EpisodeInterior.lean) constructs the finite replay from before Begin to a registry related to the closing probe, following the exact deletion filter and preserving the interior's source-derived root-command sequence and payloads. |
| Birth and capture correspondence at the closing cut | The indexed interior replay retains original event indices as stamps and derives the raw tokens from its own actual endpoints. [EpisodeAnnotations](../proofs/Cordis/Repairs/EpisodeAnnotations.lean) checks equality of live birth stamps and saved capture indices, relates the tokens, and proves that related annotations transport an incarnation-aware discharge. The closing probe's notes are the actual post-unload notes with the withdrawn births erased. |
| Guarded source history | [GuardedHistory](../proofs/Cordis/Repairs/GuardedHistory.lean) derives live birth stamps, origins of actual inverse captures, and partial slot histories from an empty-origin source using the corrected unload rule. [GuardedEpisodeDependencies](../proofs/Cordis/Repairs/GuardedEpisodeDependencies.lean) derives the committed provider intervals and selects the latest closing Begin from those same transitions. |
| Guarded closing and suffix replay | [GuardedEpisodeBoundary](../proofs/Cordis/Repairs/GuardedEpisodeBoundary.lean) identifies every omitted live child by its actual birth capture and proves it removable at the guarded close. `project_suffix` starts with the source's actual guarded suffix. It preserves the root commands and retained stamps, including events of a later incarnation at the same name. [EpisodeSuffix](../proofs/Cordis/Repairs/EpisodeSuffix.lean) also gives the earlier composition from a native interior when a legal guarded suffix is supplied. |
| Retained guarded unload in the interior | [GuardedEpisodeUnload](../proofs/Cordis/Repairs/GuardedEpisodeUnload.lean) proves the actual guarded step at the rollback probe, with the original stamp and the next probe's notes. Both orders of discharge are justified by the source's partial slot histories. They reach structurally related registries under the typed operation contracts. |
| Guarded opening and phase steps | [GuardedEpisodeReplay](../proofs/Cordis/Repairs/GuardedEpisodeReplay.lean) identifies the opening probe and notes exactly with the source cut before Begin. It proves that retained rows preserve their controls and foreign binding domains, that an omitted child cannot take a lifecycle step, and that retained Begin, Leave, bare Divert, and unit landings reach the exact next probe and notes. |
| Guarded commands and allocations | [GuardedEpisodeCommands](../proofs/Cordis/Repairs/GuardedEpisodeCommands.lean) retains legal Insert, Retire, and Remove with their payloads, root classification, and annotations. Commands against withdrawn children stutter on both registry and notes. Retained allocation keeps its child name, component, outcome, and stamped retirement capture. An older capture cannot match the new birth. |
| Retained operations and provisions at guarded probes | [GuardedEpisodeOperation](../proofs/Cordis/Repairs/GuardedEpisodeOperation.lean) locates the same occupied owner and derives the partial evaluations from the source slot history. The operation retains its outcome and records a related inverse. A provision keeps its literal, continuation, and restriction. The marked endpoints and the new notes are related to those of the next probe in Iter, Finish, and landed Divert. |
| Guarded selected-actor omission | [GuardedEpisodeOmission](../proofs/Cordis/Repairs/GuardedEpisodeOmission.lean) checks exact registry and note stuttering when the selected actor takes an interior lifecycle step. It uses primitive recovery for actual operations and provisions and the matching birth stamp for an allocation. |
| Repaired Lemma 79 over the complete history | [GuardedEpisodeExcision](../proofs/Cordis/Repairs/GuardedEpisodeExcision.lean) selects an actual closing episode at a quiet endpoint and constructs the full legal shortened history under the typed operation contracts. It preserves the root command sequence and table observation, preserves quiescence, and proves that every row erased from the final comparison is removable and nonroot. [GuardedEpisodeExample](../proofs/Cordis/Repairs/GuardedEpisodeExample.lean) exercises the full replay on a ten-event history where a removed child's name and provision are reused by a root with a live binding. |
| Repeated episode excision | [GuardedReindex](../proofs/Cordis/Repairs/GuardedReindex.lean) embeds compact indices into the retained source stamps, preserving every guarded retirement decision and the final notes. [GuardedNormalization](../proofs/Cordis/Repairs/GuardedNormalization.lean) iterates the strictly shortening excision until no closed episode remains. Root commands, table observation, quiescence, and total provisions at the endpoint are preserved. The endpoint comparison supplies a sequence of removable nonroot rows, checked in removal order. |
| Lifecycle and command guards after excision | [GuardedOpenHistory](../proofs/Cordis/Repairs/GuardedOpenHistory.lean) rules out Leave, Divert, and Unload in a quiet history with no closed episodes. It recovers the native indexed trace, root-command provenance, and active support order. The source rules also exclude commands against installed rows in this history. |
| Adjacent root-command exchanges after excision | [GuardedOpenExchange](../proofs/Cordis/Repairs/GuardedOpenExchange.lean) carries a root across the preceding activation or eligible child command, preserving the exact endpoint and both the root and nonroot event subsequences. [HistoryProvenance](../proofs/Cordis/Repairs/HistoryProvenance.lean) proves exactly three possible child-removal barriers in a legal pair. They are same-name reuse, release of a provision declaration, and establishing the leaf guard for removal of the parent. The guarded exchange is possible exactly when the command guards admit it. |
| Repeated root-command placement | `push_roots_to_barriers` decreases the sum of root-command positions at each exchange. Every root command after the first cut is preceded by another root or an actual child removal that enables it. `eliminate_closed_episodes_and_place_roots` composes this phase with the iterative deletion proof and keeps its stated endpoint comparison. |
| Earlier activation targets | [GuardedOpenHistory](../proofs/Cordis/Repairs/GuardedOpenHistory.lean) derives a later Iter or Finish's earlier code, stack, view, and target from the actual prefix. An earlier Begin target exists exactly when the row already exists and the actual selected providers on required keys exclude the preceding actor. The primitive exchange supplies the earlier successful landing under the typed callback contracts. |
| Activation exchanges in a full guarded history | [ActivationAnnotations](../proofs/Cordis/Repairs/ActivationAnnotations.lean) proves that at the shared cut each new birth and inverse capture retains its respective event's stamp, with the exchanged raw inverse words related. [GuardedActivationExchange](../proofs/Cordis/Repairs/GuardedActivationExchange.lean) replays the guarded suffix under the typed operation contracts and reindexes the complete history. The result retains the original root sequence, quiescence, and the related endpoint with birth and capture correspondence. |
| Exact prefix and related suffix of an activation exchange | [GuardedActivationExchange](../proofs/Cordis/Repairs/GuardedActivationExchange.lean) keeps all source registries and annotations through the splice cut literally. It compares each registry and its notes after the swapped pair and preserves the root classification at each retained command cut. |
| Lemma 78 and both directions of a command exchange | [GuardedOpenExchange](../proofs/Cordis/Repairs/GuardedOpenExchange.lean) proves that a subsequent command crosses an activation exactly when it does not act on a child just born. In the other direction, a previous insertion stays put exactly when it supplied the acting row. A retirement always crosses, and a removal crosses exactly when the activation's births still work with the removed row present. The full guarded exchanges preserve the endpoint, root payloads, and birth and capture stamps. |
| Ordering the lifecycle runs | [GuardedActivationOrder](../proofs/Cordis/Repairs/GuardedActivationOrder.lean) uses actual Begin events as ranks and proves that these order the active support graph. Repeated guarded swaps group activations by actor between command cuts. An inverted pair moves an Iter or Finish earlier, so its prerequisites come from the installed view of that actor. [GuardedNormalization](../proofs/Cordis/Repairs/GuardedNormalization.lean) composes this with closed-episode excision and root placement, preserving table observation and the justified endpoint relation after vestige erasure. |
| A release inside one surviving episode | [EpisodeReleaseBarrier](../proofs/Cordis/Repairs/EpisodeReleaseBarrier.lean) gives a quiet, open-only trace in which one parent allocates children at both Iter and Finish. Both reserve the same key. The first child is retired and removed between the landings. The second birth has a distinct fresh name, and Lean rules out every alternative name while the first reservation remains. The same program forbids an adjacent Iter and Finish of one actor on any registry. |
| Two episodes that must interleave | [EpisodeInterleaving](../proofs/Cordis/Repairs/EpisodeInterleaving.lean) gives a quiet, open-only history with total provisions and two roots independent in the support graph. Every quiet open replay preserving the endpoint's essential rows must take a P step, then a Q step, then another P step. The obstruction survives all permitted vestige erasures and endpoint renaming under the structural typed comparison. |
| Stage ordering at actual barriers | [GuardedCausalOrder](../proofs/Cordis/Repairs/GuardedCausalOrder.lean) iterates legal exchanges across command cuts and removes all remaining adjacent inversions of the specified priority. Roots move earlier wherever the pair permits it. Open activations are ordered by actual openings, and an Iter or Finish can move earlier through a child command when the command guards permit. The construction orders an arbitrary quiet guarded history after excision, preserves the root sequence and all surviving event payloads, and keeps the justified endpoint comparison. |
| Target correspondence through normalization | [GuardedReindex](../proofs/Cordis/Repairs/GuardedReindex.lean) records each surviving event's original stamp, actual actor birth and component. [GuardedNormalization](../proofs/Cordis/Repairs/GuardedNormalization.lean) composes the correspondence through every closed-episode deletion, and [GuardedCausalOrder](../proofs/Cordis/Repairs/GuardedCausalOrder.lean) carries it through the complete sequence of legal exchanges. [GuardedBirthAddresses](../proofs/Cordis/Repairs/GuardedBirthAddresses.lean) recovers the old and new addresses of every surviving retirement and removal from the corresponding birth stamps and proves their target components equal. |
| Address stability under stage exchanges | [GuardedBirthAddresses](../proofs/Cordis/Repairs/GuardedBirthAddresses.lean) proves that two exchanged events cannot change a root's insertion ordinal or a parent's allocating-stage ordinal when the pair preserves the root-insertion order and consists of different actors' stages or commands. This yields literal preservation of each acting incarnation's recursive address through the exchanges used by both normalization procedures. [GuardedAddressSchedule](../proofs/Cordis/Repairs/GuardedAddressSchedule.lean) gives the per-event equality of addressed commands, including their target components. The compacted history remains the reference for this literal address equality because excision can change ordinals. |
| Ordering enabled openings | `normalize_by_event_priority` assigns priorities to original event stamps and carries them through deletion and exchanges. A later Begin can move earlier when the earlier cut admits its actual target. The proof preserves root commands, command targets, quiescence, total provisions at the endpoint, and the comparison after permitted vestige erasures. |
| Least order reachable from the surviving history | [GuardedCanonicalOrder](../proofs/Cordis/Repairs/GuardedCanonicalOrder.lean) minimizes the lexicographic event-priority word over complete guarded exchange paths. Each path stays within the original name set. Root commands move earlier up to actual command barriers, and equal priorities are resolved by the surviving event stamps. Every minimizer places the same source event at each cut. The normalization records the exchange path and the correspondence back through excision. |
| Repaired Theorem 80(1) in the fixed name set | [GuardedCanonicalSchedule](../proofs/Cordis/Repairs/GuardedCanonicalSchedule.lean) selects the least addressed priority word among quiet legal survivors with fixed addressed input and commands placed at actual birth barriers. The length and full addressed order agree for any two canonical histories for that input. The literal root command sequence is decoded using the original insertion names and birth ordinals. Every surviving addressed event occurrence is retained, and the original endpoint is compared after justified vestige erasures. Equal canonical orders give checked cut agreements at every cut. [StagePriorityExample](../proofs/Cordis/Repairs/StagePriorityExample.lean) checks the common order over three names, all occupied at both canonical endpoints. |
| Distinct locally ordered schedules with the same input | [StagePriorityExample](../proofs/Cordis/Repairs/StagePriorityExample.lean) checks two quiet nine-event histories with the same addressed root insertions and root priorities. In both schedules the consumer must wait for the provider to finish. The independent root can open on either side of that pair. Both histories have total provisions at every cut and reach the same endpoint with a real binding. Their first openings have different birth stamps, so ordered matching fails at that cut. |
| Endpoint comparison from aligned open schedules | [GuardedConfluence](../proofs/Cordis/Repairs/GuardedConfluence.lean) composes the two normalization endpoint relations with matched open schedules. Under the child-continuation contract it produces a name bijection and permissible vestige erasures on both original endpoints. It proves comparison of the retained control fields, each observed table coordinate under the bijection, and the paper's owner-free table observation. |
| Reconstructing matched stamps from addressed schedules | [GuardedAddressSchedule](../proofs/Cordis/Repairs/GuardedAddressSchedule.lean) maps a common root path to the common insertion position and a common child path to the common parent-stage position. The next addressed event and the matched prefix alone determine the required raw stamp match. Lean uses that match to advance the state and saved-word comparison, and [GuardedConfluence](../proofs/Cordis/Repairs/GuardedConfluence.lean) applies the endpoint proof to equal addressed open event orders. [GuardedBirthExample](../proofs/Cordis/Repairs/GuardedBirthExample.lean) now obtains its cut comparison this way through removal and raw name reuse. |
| Aligning the next external command | [GuardedCommandAlignment](../proofs/Cordis/Repairs/GuardedCommandAlignment.lean) derives the other execution's next command from the shared surviving addressed input. When one side is already at that command, the matched prefix identifies its target incarnation if it is a retirement or removal. The proof moves the other command across its preceding activations, preserving the whole command word and exact endpoint. If one matched run is already quiet at its endpoint, the other has also finished. |
| Earliest commands at birth barriers | `push_commands_to_birth_barriers` moves every eligible command, including child removal, across preceding lifecycle events. It preserves the full addressed command word, original root order, exact endpoint and source stamps. At a matched cut, a normalized history must issue the same next command whenever its peer is already there. If a normalized history can take a lifecycle step while its peer is heading toward a removal as its first pending command, the removed incarnation must be born after the matched cut in the peer. |
| Finding and aligning a surviving activation | [GuardedActivationOccurrence](../proofs/Cordis/Repairs/GuardedActivationOccurrence.lean) shows that the addressed command word contains no retirement of an incarnation that activates in a quiet open history. Equal surviving input therefore lets the other run keep the matching incarnation enabled until its first actual activation. [GuardedActivationAlignment](../proofs/Cordis/Repairs/GuardedActivationAlignment.lean) moves that event across a command-free block, deriving Begin readiness by renaming the matched cut and deriving the same Iter or Finish rule from the paired primitive outcomes. The exchanges preserve the full addressed command word and the typed endpoint relation. |
| Confluence for a command prefix and an activation suffix | [GuardedActivationAlignment](../proofs/Cordis/Repairs/GuardedActivationAlignment.lean) aligns an entire command-free suffix after a matched cut. If all commands come first in one open reduction, it also constructs the matched prefix from equal surviving addressed input, allowing interleaving in the other reduction. [GuardedConfluence](../proofs/Cordis/Repairs/GuardedConfluence.lean) obtains the endpoint equivalence for this case, including the permissible original endpoint erasures. [StagePriorityExample](../proofs/Cordis/Repairs/StagePriorityExample.lean) aligns both complete schedules after their three root insertions, moving the independent opening across four provider and consumer activations. |
| Releases crossed by an activation | [GuardedReservationAlignment](../proofs/Cordis/Repairs/GuardedReservationAlignment.lean) derives the same child component and birth address for the first activation of the matched waiting actor. The two actual release orders then rule out any conflicting provision reservation at an intervening removal. The guarded swap across the removal is legal exactly when the activation does not reuse the removed row's raw name. |
| Alignment up to the raw-name obstruction | [GuardedActivationAlignment](../proofs/Cordis/Repairs/GuardedActivationAlignment.lean) repeatedly aligns the next external command or the first pending activation. It yields a complete common addressed schedule and an exact endpoint cut comparison, or a matched prefix and an actual removal immediately followed by a birth reusing that raw name. Either result preserves the entire surviving addressed command word and the typed endpoint relation. The checked reservation example applies the activation exchange across an actual child removal. |
| Replaying a changed draw | [GuardedDrawReplay](../proofs/Cordis/Repairs/GuardedDrawReplay.lean) constructs each ordinary command and activation from the projected cut while keeping the real accumulator. The same program replays the chosen primitive outcomes under the child-continuation contract. The name match can change between events if it agrees on the live names at the intervening cut. The exact birth addresses, addressed event schedule, existing command target components, and raw root insertion payloads are preserved. |
| Crossing a removal after redrawing its replacement | [GuardedIncarnationRedraw](../proofs/Cordis/Repairs/GuardedIncarnationRedraw.lean) replays a swap of two names during a child's lifetime. Both must be vacant where the permutation changes, and it must fix root insertions. The other name may be occupied by another child inside the interval. Both live birth stamps follow the swap. The resulting activation can cross the removal by the same proof as for an entirely unused name. [GuardedReservationExample](../proofs/Cordis/Repairs/GuardedReservationExample.lean) redraws a child at stamp 4 to name 3, later reuses 3 at stamp 8, and verifies that the parent's old capture leaves the new child untouched. |
| Complete alignment with spare names | [GuardedCompleteAlignment](../proofs/Cordis/Repairs/GuardedCompleteAlignment.lean) uses the distance to the first pending activation to terminate successive redraws and exchanges. A second induction matches every command and activation from the empty cut. The endpoint comparisons compose under renaming, and the surviving addressed command word stays exact throughout. |
| Repaired Theorem 80(2) over an arbitrary fixed name set | [GuardedNameExtension](../proofs/Cordis/Repairs/GuardedNameExtension.lean) embeds both surviving histories in the disjoint union of their original names and natural numbers, preserving the typed outcome choices, actual transitions, birth stamps and addressed input. After alignment it restricts the live endpoint correspondence to a permutation on the original names. Parent closure and provider support justify the restriction on the referenced names. [GuardedConfluence](../proofs/Cordis/Repairs/GuardedConfluence.lean) composes the comparison with the justified vestige erasures of the original endpoints. [StagePriorityExample](../proofs/Cordis/Repairs/StagePriorityExample.lean) applies the theorem with all three original names occupied. |
| Actual targets of retirement and removal | [GuardedOpenProvenance](../proofs/Cordis/Repairs/GuardedOpenProvenance.lean) derives the target's birth stamp from any guarded command trace. After excision, the stamp of a child-directed command identifies its parent's actual creation event and the exact component it allocated. |
| Renaming an entire guarded history | [GuardedRenaming](../proofs/Cordis/Repairs/GuardedRenaming.lean) moves lifecycle steps, command targets, birth stamps and the recorded inverse words. The corrected unload commutes with this renaming and the root commands retain their order and components. [GuardedEpisodeExample](../proofs/Cordis/Repairs/GuardedEpisodeExample.lean) checks an unchanged program through a renamed child, its removal, and reuse by a root that provides a live binding. |
| Birth matching at individual cuts | [GuardedBirthMatching](../proofs/Cordis/Repairs/GuardedBirthMatching.lean) derives at most one actual birth per event. An injective correspondence of live stamps covering both cuts extends to a name permutation. It can pair a new draw while keeping earlier live matches, advances through paired successor domains, and identifies the actual targets of retirements and removals. |
| Matching actual landings and their captures | [GuardedLandingMatching](../proofs/Cordis/Repairs/GuardedLandingMatching.lean) derives both actual Iter/Finish landings and their common code from the source cuts. Unit, provision and operation yield the same next code. For allocation the selected code agrees exactly when the continuation agrees on the two actual child outcomes. The new child has the same component, and its parent, capture, and successor notes follow the matched births. |
| Matching complete open schedules | [GuardedScheduleMatching](../proofs/Cordis/Repairs/GuardedScheduleMatching.lean) derives registry, table, live-birth and saved-word agreement at each cut with corresponding ordered activation kinds, actual actor and command-target births, and insertion payloads. The proof uses uniqueness of the provider selected by Begin at each required key. [GuardedCutState](../proofs/Cordis/Repairs/GuardedCutState.lean) retains just those view coordinates and shows that changing a permutation on vacant names leaves this registry comparison intact. The matching theorem allows independently drawn names and compares actual saved-word replays with the same cut permutation. |
| Guarded unload with different historical names | [GuardedBirthReplay](../proofs/Cordis/Repairs/GuardedBirthReplay.lean) compares the actual recorded words. Two saved child retirements at corresponding birth stamps both fire or both skip, and firing uses the current matched names. Related ordinary inverses and those retirement tests preserve the comparison throughout replay and at the two actual unload endpoints. [GuardedBirthExample](../proofs/Cordis/Repairs/GuardedBirthExample.lean) checks two traces that need different live permutations before and after reuse. The parent still holds the two different raw child names at unload, and the reissued root survives in both. |
| Actual provider lifetimes and unload prefixes | [GuardedEpisodeDependencies](../proofs/Cordis/Repairs/GuardedEpisodeDependencies.lean) obtains the provider's single actual birth stamp and retained binding throughout a consumer's installed interval. [GuardedHistory](../proofs/Cordis/Repairs/GuardedHistory.lean) shows that every prefix of the actual unload word retains dependency support and inverse routes. A saved foreign operation has a retained provider with a bound slot at each such cut. |
| Binding and callback domains at every replay cut | [ReplayBindingDomains](../proofs/Cordis/Repairs/ReplayBindingDomains.lean) proves each saved ordinary inverse finds its binding and that its partial callback succeeds at that cut. This covers own-slot operations before their saved restriction, foreign operations, and in-order selections from an actual word. [ReplayBindingExample](../proofs/Cordis/Repairs/ReplayBindingExample.lean) checks an operation followed by a restriction on one genuinely bound slot, with rejection of an out-of-domain value. |
| Partial Definition 58 and comparison at reachable cuts | [GuardedPartialApplications](../proofs/Cordis/Repairs/GuardedPartialApplications.lean) derives the chosen partial application, the resulting tables, and the table-preserving edit of every guarded rule. [GuardedPartialComparison](../proofs/Cordis/Repairs/GuardedPartialComparison.lean) proves the two directions of Lemma 60 for same-index reachable cuts with related controls and actual annotated captures under the typed operation contracts. Each matched transition has its own checked partial factorization. [GuardedBirthReplay](../proofs/Cordis/Repairs/GuardedBirthReplay.lean) compares every paired replay prefix and supplies both words' strict domains across a supplied birth correspondence. |
| Frozen functions in Definition 58 and Equation (54) | [ScopedReplayComparison](../proofs/Cordis/Repairs/ScopedReplayComparison.lean) evaluates a fixed captured word as a partial map across arbitrary admitted table-related probes with the required provider declarations. It compares definedness at every prefix and derives the scope of actual words from the guarded history. [FrozenGuardedApplications](../proofs/Cordis/Repairs/FrozenGuardedApplications.lean) proves exact agreement between the identity, fixed-draw landing and guarded replay functions and their native applications. It transfers a chosen source application to the related cut, where the local phase selects the same code or its own related accumulator. |
| Complete stored iterators and repaired Lemma 60 | [ScopedIteratorObservation](../proofs/Cordis/Repairs/ScopedIteratorObservation.lean) compares each head's output, returned partial inverse and selected continuation on their own domains, then compares execution to the end. [GuardedIteratorProvenance](../proofs/Cordis/Repairs/GuardedIteratorProvenance.lean) derives entry and remaining grammars from actual admitted births and selected native continuations. [ScopedEquation54](../proofs/Cordis/Repairs/ScopedEquation54.lean) assembles all function-field comparisons and proves that guarded steps preserve them in both directions along with their Definition 58 factorizations. [GuardedEpisodeExample](../proofs/Cordis/Repairs/GuardedEpisodeExample.lean) applies the theorem to the Finish that publishes a binding after raw-name reuse. |
| Domains on episode-deletion probes | [GuardedEpisodeInterior](../proofs/Cordis/Repairs/GuardedEpisodeInterior.lean) derives the partial application of every retained interior step on the canonical rollback probe. In particular a retained unload can apply its complete saved word after the selected rollback. The selected episode has no dependents at that cut, and the withdrawn children have empty tables. |
| Raw orchestration input and Theorem 80(2) | [ChildCommandConfluence](../proofs/Cordis/Repairs/ChildCommandConfluence.lean) checks two quiet, contiguous histories with the same ordered commands and fresh draws. The target of their shared retirement has a different birth actor and component. One endpoint provides a key absent in the other, even after arbitrary renaming and permitted vestige erasures. |
| Historical child addresses and Theorem 80(2) | [EpisodeAddressConfluence](../proofs/Cordis/Repairs/EpisodeAddressConfluence.lean) checks two native quiet histories with the same raw commands, recursive birth addresses, target payloads and name-insensitive program. The first child of a single parent is born under the old provider in one run and under its replacement in the other. The shared child commands disappear under the first checked excision and survive in the second. One endpoint has a binding absent from the other. No endpoint-preserving open reductions can give this pair a common addressed event order. |
| Orchestration input addressed by birth | [GuardedBirthAddresses](../proofs/Cordis/Repairs/GuardedBirthAddresses.lean) addresses a root by its insertion ordinal and a child by its parent's address and allocating stage ordinal within that parent's incarnation. Each actual birth has a unique address, and each address refers to a unique birth stamp within its trace. Retire and Remove record the actual target's address and component, and whole-history renaming preserves both. [GuardedReservationExample](../proofs/Cordis/Repairs/GuardedReservationExample.lean) distinguishes the two histories in the raw-name counterexample, checks identical addressed input across different draws and reuse, and moves a root insertion across two lifecycle steps to change the child's birth stamp while preserving its addressed input and endpoint. |
| Release order across different schedules | [GuardedReservationOrder](../proofs/Cordis/Repairs/GuardedReservationOrder.lean) derives maximal lifetimes from actual presence and recovers their exact removal commands and birth stamps. Two distinct incarnations declaring the same key have disjoint lifetimes. The earlier removal must precede the later allocating event. For competing births at the same addresses, equal ordered addressed removals force the same birth order across traces. |

### Why the provision proof is a repair

For this primitive, fix the actor n and its component c. The comparison domain
contains all finite rooted registries satisfying ownership and disjointness
in which n is present with c. It does not fix the actor's phase, the other
fibers, or the tables. The observation remains precisely table observation.

If c declares provision k, ownership and disjointness make n the only possible
owner of a binding at k in every compatible state. Hence table-equivalent
inputs agree on whether n's k-slot is empty. When it is empty, both provision
calls succeed and install the same value; when occupied, both calls fail.
The other keys do not change. The captured restriction is defined exactly
when k is bound, removes that binding, respects the same comparison on all
compatible probes, and recovers the original input after provision. These
facts prove the witness, rather than postulating it as a property of a new
domain. An explicit instance reproduces the original nonempty output.

The corresponding paper amendment should state the compatible domain as an
index of the effect and quantify witness respect over that domain. Its partial
head and inverse must retain their real domains. Definition 58's away-from-
source evaluations then need explicit domain-membership proofs. Treating the
index as an additional observable field, or merely changing a global function
to a global partial function, would be a different proposal.

### Bound operations and their continuations

For an operation at key k, fix the actor and its component, the provider and
its component, and the interface route selecting that provider. All table
values remain variable. Ownership and disjointness make observation of k
agree with observation of the selected provider's slot. A scalar witnessed
operation therefore lifts to a registry operation, including agreement of
the two captured inverse functions on every pair of compatible probes.
The inverse always uses the owner captured by the forward operation.

`operation_witnessed` needs only observational scalar recovery. Where the
scalar inverse restores exactly, `operation_exact_recovery` restores the
entire registry exactly. The recursive operation-only grammar explicitly
uses that stronger scalar contract; it does not infer exact restoration
from observational restoration. Its continuation is selected by the actual
typed outcome, and the witness covers every reachable head.

`step_compatible` and `trace_compatible` derive the route's constancy from
native view constancy during an installed interval. For traces from the empty
registry, `trace_compatible_from_installed` derives provider presence too.
The native retained-provider invariant keeps the provider present throughout
the consumer's installed interval, including cleanup. A removal and later
reuse would end that continuous presence.

### Allocation needs a changing domain

The allocation boundary is not cured by the fixed-component provision
domain alone. Let P have no dependencies or provisions and be reloading a
stage that creates a child declaring k. An unrelated root B declares k, has
an empty table, and is retired while inactive. Compare the registry before
and after removing B. P has the same component, phase and empty interface;
every coeffect table is empty in both states. A proposed child name C is
fresh in both states. Yet the insertion guard rejects P's child before B's
removal and permits it afterwards. The conflict concerns declarations,
not a live binding or a particular choice of fresh name.

The checked local repair makes that applicability part of the input domain:
P is present with its fixed component and the native child insertion guard
holds. The output domain contains P and the new child with its captured
component and parent. Birth preserves every existing table and adds an empty
one. Its captured retirement preserves every table and remains within the
output domain, so it respects table observation on all compatible probes
and recovers the input's table observation. The positive example uses the
same cleared registry and actually creates and retires C.

The birth output lies outside the input domain where C must be fresh.
Retirement leaves C retired and present, so exact registry recovery would
be false. The common interface has a source and a target, with a partial
inverse on the target and recovery stated across domains using table
observation. The checked iterator carries those domains through each
successful outcome-selected continuation. A link proves that its output lies
in the native tail's chosen input domain; the branch cannot hide a failed
link by turning it into a new observable failure.

The low-level iterator takes continuation links as premises. The admission
compiler constructs those proofs from the native finite grammar. For each
head it requires the native primitive's input scope and admission of the
successful result to the continuation actually selected by that call. A
failure of an admitted partial operation keeps its original failure.
Failure of an entry condition excludes the probe from that scope. This
supplies the scope explicitly in place of the paper's global map.

Every successful native calculation from an actor-compatible registry
belongs to a generated scope. A successful foreign read has an input
provider because allocations create empty tables and foreign writes can
only update an existing binding. The actor's committed route stays fixed
under the calculation's landings. Lean derives the provider component at
the input and extracts the fresh draws from the actual saved retirement
tokens. Two probes of one generated iterator share those route and draw
choices. The mixed example checks both native branches of its name-dependent
program. Draw 2 provisions 42 and draw 3 ends at allocation.

Rollback needs its own domain proof. The proof carries the intersection of
the preceding heads' inverse domains along the selected branch. A native
landing can add a fresh row, and an inverse can retire a row. Both preserve
the component, parent and phase of each existing row and maintain structural
well-formedness. These facts maintain the actor and bound-provider scopes,
the lookup route, and the newborn row, and yield the required inverse domains
directly for each continuing primitive. The terminal unit can use any input
domain because it has no tail.

Each successful scoped calculation now returns a partial composed inverse.
When a tail restores an output's tables, the restored probe lies in the
preceding head's inverse domain. Respect of the actual saved head inverse
therefore transfers both its success and its observed result to that probe.
The mixed calculation restores all original table coordinates, leaves the
empty retired child, and returns failure on a second admitted probe where
the saved dependency inverse receives zero. The same failure transports
to draw 3. Across lifecycle boundaries, an actual child incarnation is
identified by the separately tracked birth. The scope predicates alone
identify its component and parent.

For genuinely different draws, the typed Land transport works through the
existing encoding and decoding theorems. It preserves each component
declaration and each binding value, and moves the owner or child in every
saved token. Translating the new child name back before invoking the
continuation keeps the original selected code. If the program itself is
held fixed, agreement of the two child outcomes on the exact next code is
necessary and sufficient at a paired native birth. This criterion concerns
preservation of the selected code; equality of all possible observations
could hold even for two distinct codes. A swap of fresh names also acts on
old references in views or saved stacks. Absence from the live registry
alone does not justify leaving those references fixed. The new scoped
comparison constructs the right-hand domains using the inverse bijection.
It compares different admitted registry inputs on their tables and transports
every entry proof, including when an operation's outcome selects a different
key or head. Each saved map is compared as a partial map on its own output
domain. The mixed example runs the entire renamed plan on draw 3.

An unchanged program has a whole-plan transport if its continuation is
invariant on child outcomes under the chosen bijection. For a successful
native calculation the weaker `landings_transport_same` condition only
examines successful birth heads of the actor. Both statements preserve the
exact selected code. A single bijection relates a coherent set of name
draws. If two executions reuse a name at different births, matching each
birth may call for different name correspondences at different cuts.

Definition 50 on p. 32 requires the registry to be finite and rooted. In the
repaired Lemma 61, the permutation maps the finite name enumeration and
transports the parent rank by composition with the inverse permutation.
Ownership and declaration disjointness give the remaining admissibility
clauses. The particular actor's probe domain follows the same component to
the renamed row. Definition 63 well-formedness and all nine labeled rules
transport in both directions. Rule reflection uses the inverse permutation.
For a fixed program, only instantiation actions can read a renamed outcome.
The packed proof therefore uses child continuation agreement at those
instructions. Guarded rule transport also renames saved inverse addresses
while keeping their recorded birth indices, and commutes with the strict
incarnation test during unload.

### Child reservations in pairwise independence

Definition 65 on p. 44 tests entanglement using the two acting components'
provisions and dependencies. The proof of Lemma 66 appeals to the table
projection when lifting independence over instantiation. A new entry has
an empty table, but the native insertion guard also checks its component's
declared provisions.

Insert roots 0 and 1 with no dependencies or provisions, then Begin each.
Both are at the first stage of the same component. That stage allocates a
child declaring one key and always returns the same next code. Root 0 can
allocate child 2, and root 1 can allocate child 3, from the shared cut. After
either iteration the new child is inactive with an empty table and owns the
reservation. The other root still has its original component and code, yet
its allocation fails at every fresh name until the reservation is released.
In the native partial interpretation, the other root originally returns a
retirement, a continuation, and a component. After the successful foreign
landing it has no yield. The example concerns definedness of the native
partial yield. The original total-map payload counterexample remains in
[PairwiseBirthBoundary](../proofs/Cordis/PairwiseBirthBoundary.lean).

The synthesized scopes introduce a second place where the reservation check
matters. In the typed mixed-key example, actor 1's increment selects an
allocation at 2. A separated actor can allocate at 2 before or after the
increment. Both primitive orders retain the increment's result, inverse and
selected code and reach the same registry. The increment's compiled input
scope is lost after the foreign birth, since its selected allocation now
lacks a fresh draw. The check for that scope must account for reservations
of selected continuations beyond the last primitive in the generated word.
This example concerns the synthesized scope in the repair.

The native calculation at an admitted probe gives a finite reservation check.
Each birth in its successful prefix persists to the last cut with its
declared provisions. Comparing those newly added rows with the actual
foreign birth descriptors covers the selected tail even if the generated
word stops earlier or the selected calculation eventually fails. To
compare the hypothetical landings used to check this scope, Lean picks a
stamp above the finitely many foreign retirement stamps. The foreign word
retains its own actual captures. The scope theorem yields admission and the
same completion status at the moved probe.

For two selected births the exact additional conditions are distinct draws
and disjoint provision declarations of the actual children. If the draw can
change, there must be another fresh choice and the same reservation check
still applies. Neither parent's empty interface implies that check. The
finite composition proof retains the selected allocating yield on all
successful applications of native foreign landings that satisfy the check
and of incarnation-checked saved inverses. The proof covers the allocating
yield at a fixed draw.

For an ordinary operation, a foreign primitive at a separated actor keeps
the route to the existing owner and key. Unit, birth and edits to another
slot leave the selected value alone. The foreign actor's own provision
cannot write a slot the local actor uses, since the separation hypothesis
excludes the key from the local declarations. If both operations use the
same slot, Definitions 44 and 46 and Equation (41) preserve both kinds of
yield, including whether the local call fails. On success they preserve the
exact outcome and compare the captured partial inverses on related probes.
The same law works through a finite word of actual named coeffect operations
and their saved inverses at that slot. The native inverse replay theorem
extracts a capture from an earlier landing and uses its actual defined
application at the replay input. For a local provision, the other actor's
write cannot fill its empty slot. A foreign coeffect operation writing that
slot would first have to read a binding there.

The forward square begins with two independently ready primitives from one
reachable cut. It derives actual landings in both orders with their original
draws and continuations under the child reservation check. Each newly saved
operation inverse is related to its original partial inverse, including
definedness at related probes. A separate determinacy proof identifies the
primitive endpoints once the source, code, and any draw agree.
At intermediate cuts the primitive square uses structural disjointness and
reflexivity on captured functions. Native landings preserve both facts. The
paired calculation theorem transports the rest of a computation across
related cuts and checks its partial captures at their typed domains before
encoding. Applying this transport at each square first moves one foreign
primitive across a complete calculation. A second induction exchanges two
complete forward calculations. The child guard is checked across the actual
births of the original words. Existing declarations persist through the
intermediate landings, so the proof can read each child component from the
original endpoint and carry that check to the tail. Both final orders keep
those child component payloads and have related control and tables.

At one retained binding the operation and earlier saved inverse form a
square. The scalar commutation law proves the inverse stays defined after
the original operation. The yield law constructs the operation after the
inverse with its original typed outcome. The two analogous replay orders
for two saved inverses follow from distinct pending occurrences in the slot
history. At an actual tracked cut a child birth also commutes with any
selected subword of the saved stack. Its empty table preserves all the word's
partial domains. The old captures are strictly earlier than the new birth
stamp, so replay cannot retire that new incarnation. Those proofs cover the
stated native cuts and their replay probes.

The partial form of the generator argument compares success and failure in
both composition orders. It applies to independent sets of generators, so
the edits within one actor can include both provision and restriction at
that actor's own slot. Native mixed words project to the owner and key of
their actual forward landings and inverse captures. A restriction starts
only at a binding. An operation inverse starts only at a binding where its
partial callback succeeds. Guarded retirement and fresh allocation leave
the table projection unchanged. The generated table theorem now proves both
orders have the same definedness and related successful tables. A complete
foreign native word also preserves the local routed operation yield and any
ready provision. For a local allocation, the additional guard is precisely
freshness against the foreign word's new draws and disjointness from its new
child declarations.

For recorded mixed words, partial table evaluation now reflects to native
writes whenever the target owners are retained. An independently executable
actor word supplies that condition. Only its actor can provision, and an
operation or restriction requires a binding. Consequently the word gives
no binding to a row that was absent at the shared source, even if it creates
a child there. Each birth also uses a name that was vacant at the shared
source because the recorded transformations never remove rows. These two
facts justify exchanging the ordinary edits with births. Retirement leaves
rows present and checks a stamp. An old retirement at the same raw name
commutes with the birth when their stamps differ. The control maps commute
literally, and the checked table maps give related results. The composed
theorem retains both orders' actual partial domains and the full stamped
registry comparison. Each native landing and each strict guarded capture
can be recorded as one of these maps, with identity for a unit step.

For the native path theorem, each original stage records its actual action,
route or draw and exact capture. A strict saved inverse records its producing
landing. The encoding and decoding theorems preserve whether a recorded path
applies. At every pair of reordered cuts, a successful foreign word can run
from the original cut to a registry related to the reordered cut. The
primitive yield comparison at these two cuts retains the exact selected next
code and relates the typed partial captures. Both orders of the complete paths
therefore agree on whether they apply. If they apply, their endpoints and
captured replies are related stage by stage. The proof derives the ordinary
edit admission conditions from the original paths and the producing component
of each saved inverse.

Cross-control compatibility follows from the actual cross-birth reservation
check and capture chronology. Each birth stamp is later than the common cut.
A retirement either comes from an earlier capture or from a birth within its
own word. An earlier capture has a different stamp from the foreign birth.
A capture from a birth within the word has a different name by the cross-birth
check. Recorded captures in a guarded history supply their producing landing,
component and earlier stamp. Every cut has a typed source, derived by decoding
the guarded transitions and replaying an encoded accumulator at unload.

### Root provenance and reuse

Each external insertion creates a root. For retirement and removal the parent
field of the entry present just before the event determines whether it targets
a root. Every lifecycle rule preserves root membership, including a child
birth and the discharge of an undo stack. This proves that the root subsequence
follows from the actual execution even when a name first refers to a child
and later to an externally inserted root. The source-based exchange lemmas keep
those classifications and all command payloads.

The birth index marks the start of uninterrupted presence at one name. Native
rules preserve the component and parent during that interval. A captured
retirement uses the index of the birth that produced it. This repair chooses
identity when the child has disappeared, including when another entry now
occupies the name. The example shows why the condition matters on actual
L-Unload. The stack tracker derives each annotation from the native landing
that pushed the token. Its projection is the original saved word in order.
Birth-indexed replay keeps all table coordinates of the original discharge
and updates a retirement flag only for a matching live birth. The unload
theorem compares that single corrected transition with its native counterpart.
Renaming an entire trace preserves every capture origin's index and maps the
tracked word and its corrected discharge. For histories at different cuts,
an injective map on birth indices preserves and reflects equality between
each saved retirement's captured birth and the current live birth, once the
live-birth map and the tracked words correspond. The adjacent command
exchanges establish those correspondences directly. The indexed vestige
suffix keeps each retained event's original stamp and calculates both
annotations from the actual compressed steps. The guarded episode and
activation exchange proofs now derive the matching cut annotations and
replay the rest of the history from their related cut states.

The separate Cordis core checkout already checks a child identity token in
`core/src/cordis/core.clj` before applying a saved retirement. Its Lean theorem
`CoreCallerCanonicalRetirement.source_captured_retirement` proves the live
source update for that check. The paper-side birth index represents the same
condition once the correspondence between successful allocations and their
runtime tokens has been established. That correspondence across reordered
and deleted histories remains an implementation connection obligation.

### What the ordering proof licenses

The fixed example becomes

```
Insert P; Insert Q; Begin P; Finish P/birth C; Retire C; Begin Q; Finish Q.
```

Q's insertion is already enabled before C's retirement. The two commands act
at different names and commute with the same endpoint. Q also exists neither
before nor after P's birth of C, so Q's insertion can move before P's Finish
and Begin by the activation-command diamond. The two root commands keep their
relative order and full components. This proves the proposed change works on
the original obstruction without changing the scheduler.

The indexed exchange proof also follows actual saved words. A command
preserves the raw words, so the adjacent activation sees the same words at
its actor before and after it moves. Its captures take its new step index.
Neither exchanged step can create and erase the same incarnation across
the pair under the diamond's premises. The two post-step indices trade
places, and all other indices are fixed. In the checked example, moving Q's
insertion across Retire C and Finish P changes Q's birth index from 5 to 3
and C's from 3 to 4. P's captured retirement follows C to index 4, and replay
at the shared cut produces the same registry.

The command barrier above explains why a general amendment cannot simply
replace “original order” with unrestricted permutation. An empty retired
child still reserves its declared provisions until it is removed. If Q declares
the same k, Q's insertion must follow that removal. This is a concrete causal
constraint enforced by the paper's own insertion guard. The barrier module
proves reachability and the guard obstruction; it does **not** assert all the
global semantic hypotheses needed for a new counterexample to Theorem 80.
For any legal removal followed by a distinct root insertion,
`remove_insert_exchange_iff` proves that the exchange is possible exactly
when the removed row has no provision in common with the inserted component.

The same reservation constraint can occur inside one surviving activation.
In the checked seven-event trace, P starts, allocates C1 at Iter, then
allocates C2 at Finish. C1 and C2 declare the same provision and use
different names. The orchestrator retires and removes C1 between the two
landings and retires C2 after Finish, leaving the endpoint quiet. Retirement
preserves C1's declaration. Only removal allows the second birth, for
every fresh name.

The printed proof on pp. 54–55 describes both keeping a child command with
its instantiation and making each episode contiguous. The example rules out
contiguity in the full event sequence if a block contains only the actor's
lifecycle events. The earlier instruction about child commands supports
allowing a required child command inside an episode's activation interval.

There is a separate obstruction even with that allowance. P temporarily
allocates a child claiming the first key. After that child is retired and
removed, Q is inserted and permanently reserves that key. Q temporarily
allocates a child claiming the second key. After that child is removed, P
finishes by allocating a child that retains the second key and becomes
active. The proof recovers the witnesses from the actual endpoint. P's
entry landing has to precede the insertion of the retained Q root. Q's
entry landing has to precede the birth of the retained P child. Both roots
stay active, and they have no dependency or parent edge between them.
Consequently neither order of disjoint P and Q episode blocks can reach the
required endpoint, even when their child commands can occur anywhere legal
and fresh names can change. A corrected ordering must admit interleaving
between different active episodes as well as commands inside one episode.

### Vestigial entries and episode deletion

For Lemma 62, a retired inactive leaf with an empty table can be erased from
the root-only calculus while all foreign events retain their payloads,
selected continuations and projected endpoints. The forward proof includes
both forms of Divert and applies the actual inverse word at Unload.
Restoration has two checked guards. A new entry needs a name and provision
keys available with the omitted row present, including when a lifecycle
step creates the entry. A parent removal requires that the restored row
does not point to that parent. With disjoint declarations these conditions
are necessary and sufficient to restore the same event and projection.

For Lemma 79, the filter includes the opening Begin at `b - 1` and applies the
interval test only to the selected actor's lifecycle events. A withdrawn
child command is selected by the current entry's birth. Lean recovers the
native instantiation that created that incarnation and proves that a later
birth cannot be deleted by the earlier episode. The audited unit example
keeps Insert and Retire and reaches exactly the original endpoint.

Once the closure boundary is reached with the withdrawn children vestigial,
the suffix theorem handles all of them together. It drops their own Retire
and Remove events while each is omitted, and stops omitting that name after
its original removal. Root command payloads, endpoint tables, and all rows
outside the final erasure set agree with the original suffix.

For one withdrawn child, the indexed theorem connects that suffix reasoning
to ordinary and incarnation-safe replay. It proves that each omitted step is
a Retire or Remove of the original child, whose root classification stays
false throughout its lifetime. Each retained step has the same actor and
rule, with native transitions between the exact projected states. The
compressed suffix uses the retained source-event indices as stamps and starts
from the projected cut's live births and saved words. The reuse example
removes the old child's Remove, keeps the root insertion at the same name,
and carries the parent's existing capture through the compressed suffix.
Replaying it leaves the unretired replacement alone. This theorem starts at the
closure boundary. The boundary theorem establishes the original surviving
children's vestigial status. The interior theorem replays to a registry
related to the closing rollback probe with corresponding annotations.
The guarded suffix projection starts at that probe and transports to the
interior replay's actual endpoint. The joined theorem has a native
interior and a guarded suffix, supplied from the corrected original cut.

The deleted episode has no installed consumer of its actual bindings at
any cut of the interval. A closing consumer would contradict the selected
episode's dependency condition. An open consumer would keep its committed
demand until the parent's unload, contradicting that rule's actual guard.
For a Begin inside the interval, the after-state's installed view identifies
the requirements used by that Begin, so the same argument covers the new
consumer. Existing operations retain their actual routing owner and an
occupied slot. The value at that slot may have changed. The actual pending
word on the slot contains only admitted operation inverses, since a
provision restriction belongs to its actor and the retained operation
cannot route to the deleted actor. Reachable slot history proves the word
defined on both sides of the call. Equation (41) preserves the actual
outcome along that word, and the corresponding yield clause preserves the
observation of the newly captured inverse as a partial map. The resulting
native Iter, Finish, and landed Divert agree with the next probe on the full
structural relation, including the newly saved inverse. Existing words inherit
their self-relatedness from reachable capture provenance.

A retained provision finds its slot empty on the source and the probe.
Reachable slot history makes the pending operation list empty at that
coordinate, and restriction provenance puts the closing actor's restrictions
on its own row. Rolling back the closing actor therefore leaves the new
literal intact. Both activation and landed Divert preserve its restriction.

`replay_from_related_probe` lifts a retained step to the endpoint produced
by a preceding replay and composes the structural relations. This uses the
repaired Lemma 32 cross-input respect premise for the chosen key setoids.
The local operation replay through the actual rollback word uses Definition
44.

For retained allocation, a new birth index is greater than every capture
already on the closing actor's word. The birth therefore changes none of
that word's retirement tests. The old word preserves the new empty row,
so replay can keep the original child draw and component even when the
name previously referred to a withdrawn child. The same argument handles
external insertion. Retirement preserves the old word even when it targets
the closing actor. Removal changes birth membership only at the erased row.
The exact command endpoints yield unchanged probes for omitted child
retirement and removal. Every retained command keeps its source-derived
root classification at its replayed cut.

When the selected actor pushes a unit, restriction, or operation capture,
exact recovery restores the original row before replaying the prior word.
When it creates a child, the pushed retirement carries the new birth
index. The newborn row is omitted and erasure commutes with the old word
at all other names. Leave and bare Divert change only the phase already
overwritten by rollback. Thus each omitted interior step leaves the
canonical probe unchanged.

For a retained Unload the two actual saved words replay successfully in
both orders on each slot. Their control effects agree because each order
preserves row metadata and sets the same union of retirement flags. The
local discharge comparison accepts fixed incarnation tests if the supplied
original endpoint uses those same tests. The finite interior theorem uses
the native labeled rules and the repaired cross-input respect premise.
It returns an indexed execution whose retained events use the source stamps.
At the closing cut, recorded birth stamps and saved capture indices agree
with the original post-unload annotations after masking withdrawn births.
The saved tokens come from the replay's actual registry and are related to
their source counterparts. Related notes also preserve every retirement
test during discharge. The guarded suffix theorem extends this comparison
through later unloads and preserves all root commands and later births.

The suffix must already be legal under the repaired unload rule. In the
checked [EpisodeClosureExample](../proofs/Cordis/Repairs/EpisodeClosureExample.lean),
the parent saves a retirement for a child at name 1. The old child is
removed, and a root is inserted under that name. The printed unload retires
the new root and makes the next root-removal command legal. The guarded
unload leaves it unretired and that command is disabled. In a source
history using guarded unload throughout, episode selection, vestige
removability, and projected suffix execution follow directly. The finite
guarded interior composes with that suffix and the unchanged prefix.
It follows the actual guarded transitions and carries the original stamp
for each retained event. The repaired Lemma 79 compares the final tables
and the annotations, preserves quiescence, and strictly shortens the
history. Its typed hypotheses are primitive recovery, coeffect
commutativity, and cross-input operation respect.

### Support and the order of episodes

Equation (62) consults predecessors of a live entry. In runs with root-only
external insertion, every consulted predecessor of an installed fiber is
installed and has a smaller episode rank. A live child's parent is installed
by capture provenance. Therefore the only edges requiring an acyclicity
premise are declared provider edges between two uninstalled names, with a live
consumer.

`lemma75_consulted_edges_wellFounded_iff` proves that this restricted
acyclicity is equivalent to well-foundedness of the consultation relation on
reachable registries. The equivalence concerns the recursion. A particular
cyclic system might still have a unique fixed point for other reasons.
`typed_support_consultations_of_uninstalled` proves well-foundedness and
uniqueness in the heterogeneous calculus. The original support equation is
unchanged, and nonempty tables are permitted. In
`lemma75_repaired_on_primitive_counterexample`, the same thirteen-step run
that refutes well-foundedness of the full relation produces a binding in
its third cut and satisfies the repaired conclusion at its endpoint.
`lemma77_typed_of_uninstalled` proves that the active set is its unique
solution at quiescence with total provisions. It uses the same restricted
acyclicity premise and derives the active set's fixed-point property from
capture provenance and the actual target bindings.

These support proofs also apply to guarded histories. A live child's
actual birth fixes its parent and the stamp of the saved retirement. If
that parent's allocating episode had closed, guarded unload would have
matched the stamp and retired the child while it was still resident.
Consequently the current parent's saved word contains the child's actual
capture, even after other incarnations of the same name have come and
gone. The guarded rank proof advances only on Begin. Guarded unload
clears the actor's view and preserves the views of all other rows.
`guarded_support_consultations` and `guarded_support_active` use
these invariants directly, and `certified_support` transfers the results
to the final rows of accepted runtime journals.

For the open-episode ordering part of normalization, installed episode ranks
order every active edge of Equation (61). Sorting a list covering the actual
finite registry yields an enumeration with each active fiber exactly once.
Every transitive active support edge puts its predecessor earlier in the list.
At a cut before the next fiber, the parent and the actual committed providers
are in the preceding prefix. If the earlier providers still supply their
bindings, the next inactive fiber can Begin with its original view.

For closing episodes, a provider edge uses a committed demand observed
during the consumer's episode. Its providing episode starts strictly earlier
and closes strictly later. A child edge uses the creation of the same
incarnation that begins the later episode. Both edges increase the Begin
index. Selecting a closing episode with the latest Begin therefore excludes
every outgoing edge to another closing episode under these actual-dependence
conditions. If a child born in that episode ever installed a view, its
installed interval would either close, producing an excluded child edge, or
reach quiescence in the same incarnation. In the latter case its captured
retirement at the parent's unload persists to the quiet endpoint, which
precludes its remaining installed. The proof uses the actual birth stamp,
so it leaves episodes of later incarnations at the same name unrestricted.
This supplies the vestige premise at the original boundary. The guarded
excision proof uses it to replay the selected interior and retained suffix.

### What counts as the same orchestration input

For root-only orchestration, `confluence_of_root_only_input` derives
matching surviving addressed inputs from the original literal root word.
The open survivors can move their commands ahead of activation, where the
same root commands determine the same cuts, stamps, and addresses. The
proof applies even when the original histories close different episodes.
The native checker derives literal root commands from the original
addressed records even in the presence of closed episodes. The
`compareRootJournals` reply checks both complete journals and certifies
endpoint agreement. The source API runs this query in a fresh checker.
The runtime example compares two histories that remove and reinsert a
root at the same raw name. One publishes and unloads a binding before
the removal. The other retires the root before it activates.

The native runtime can certify a limited difference in addressed inputs
directly. `sameJournalInputUpToVestigeSuffix` finds matching quiet open
prefixes, validates the actual trailing removal proposals, and proves
endpoint agreement by composing the permitted vestige erasures. The
checked example uses different child draws and only one history performs
the final child removal.

Theorem 80(2), p. 54, quantifies over sequences taking the same orchestration
steps. Its proof on p. 55 uses a bijection matching the instantiation trees
and treats orchestrator retirements as shared. That argument also needs the
commands to act on corresponding births. A command applied to a drawn name
can resolve to different children when the schedule changes who draws it.

Insert roots P and Q in that order. Neither has a dependency or provision.
P's sole instruction creates a child that provides 1 at key `false`.
Q's sole instruction creates a child that provides 1 at key `true`. All
instructions end after landing and ignore their outcomes.

| First root to activate | Name 2, retired and removed before it begins | Name 3, activated after its parent | Final bindings |
| --- | --- | --- | --- |
| P | P's child | Q's child | `true ↦ 1` |
| Q | Q's child | P's child | `false ↦ 1` |

Both histories put the two root insertions first, apply `Retire(2)` and
`Remove(2)` immediately after the first birth, and draw 2 and 3 in that order.
Each surviving actor has one contiguous Begin–Finish episode, ordered by
actual support. Both satisfy total provision at every cut and the repaired
stage-order predicate. `retirement_at_actual_birth` recovers the target from
the execution's notes, and `different_retirement_targets` shows that even
renaming its row cannot match the other command's target. Each endpoint
contains a key the other lacks, so owners and values can be compared under
any renaming and value setoid without removing the difference. Erasing
removable vestiges preserves every table coordinate.

A repair that keeps child-directed commands should compare those commands
by the actual births they target, with the correspondence preserving the
parent and the component created by the matched landing. This fits the
proof's use of matched instantiation trees and the section's treatment of
orchestration as input. Equal draw order, equal target spelling, and equal
numerical birth stamps are each insufficient. Matching the parent and
component of the command target distinguishes that pair.

The addressed command list uses each root's insertion ordinal and the
allocating stage's ordinal within its parent incarnation. Command labels
carry the actual target component. A legal exchange of an independent root
insertion with two lifecycle steps is checked to preserve this list while
changing the child's birth stamp. Equal ordered removal addresses also
fix the relative births of competing reservations for one key.
`normalize_stages_at_barriers` now constructs one injective map from the
normalized events and their actor births back to the original history.
The same map relates command targets when an earlier deleted stage
changes a birth address's ordinal. The compacted episode example moves a
root retirement from stamp 4 to stamp 2 and proves that it still addresses
the original root with its component. The independent-insertion example
checks that the composed map sends the moved child's birth stamp 3 to 4.

### A command can match a historical birth and still disappear in only one reduction

The rendered v1 pages 54–55 confirm that Theorem 80 includes orchestration
steps on instantiated fibers and treats orchestrator retirements as shared
when comparing the reduced instantiation trees. The argument needs to
establish that the corresponding targets survive episode deletion in both
runs or are withdrawn in both.

Give a provider V key `false`. Give parent P a requirement for that key
and one instruction that instantiates C, which provides key `true`.
Both executions insert V and P, retire and remove V, insert a replacement
V, then retire and remove C. The C commands target the first allocating
stage of P in both runs. The target components and even the raw names agree.

| P's first episode | What the shared child commands remove | Quiet endpoint |
| --- | --- | --- |
| P opens under the old V. It unloads after V leaves and its inverse retires C. | The child from that closed episode. P later opens under the replacement V and creates another C. | `false ↦ 7` and `true ↦ 7` |
| P first opens under the replacement V. | The child from P's surviving episode. | `false ↦ 7` |

The native and incarnation-checked unloads agree at every cut in these
runs. Both runs satisfy total provision at all cuts. They use no
dependency-operation callbacks, and every continuation ignores its outcome.
The difference in the domain of the union table survives the permitted
endpoint erasures, all owner renamings and every value observation.
The late run retires the old provider while the parent could still start.
A requirement that each command begin at a quiescent cut excludes that
schedule. Theorem 80 states quiescence at the endpoint.

The checked Lemma 79 excision drops the old child's commands from the first
run and preserves the child commands in the second. A repair that retains
child-directed commands can require matching their surviving targets in
the surviving instantiation trees, with the effect of permitted deletions
stated explicitly. This separates the two runs above. The repaired endpoint
theorem now proves confluence from that premise under the typed operation
and child-continuation contracts.

## Scoped Equation (54) and Lemma 60

The guarded comparison retains matching code identifiers, rule guards,
actual captured inverse addresses and live birth stamps. It compares
iterator functions recursively for every common choice of routed provider
and fresh draw, on the source and inverse domains of the selected stage.
It compares accumulator functions on arbitrary table-related probes
retaining the captured provider declarations. The note projections ensure
that these are the words the stored phases carry. The original table-only
function comparison can identify two births that create different entries.
The matched guards and captured data are therefore explicit premises of
the repaired comparison.

The component grammar enters at each actual birth. Begin starts at the
entry code, while Iter selects a continuation in the same grammar. All
other guarded rules retain the remaining codes or replace the phase with
one carrying none. The proof of Lemma 60 derives the grammar for the
resulting fields from these facts and the admission of any new component.
It checks both the matched rule and the two strict applications of
Definition 58. The concrete provision example reaches a nonempty table
after reusing a child's raw name.

### Repaired Lemma 66

[lemma66_scoped](../proofs/Cordis/Repairs/Lemma66.lean) ranges over two distinct
names at any two guarded cuts. Each component inherits its entry grammar
from the actual event that introduced its row. For a separated pair,
`EntriesCommute` compares both partial compositions at any two
table-related probes admitted by both words. It checks failures in either
original word and at reordered prefixes. `EntryYields` checks both
directions of yield preservation, including the typed outcome, complete
selected continuation, saved inverse on all table-related admitted probes,
and exact child component. The overlapping pair has a declaration witness
and the commutative-key conclusion.

The scoped probes retain both acting components and the provider choices
of their generated heads. Checks on the actual chosen calculations reserve
all their selected births, including stages beyond the end of a generated
word and the successful prefix of a calculation whose last call fails.
Cross-word control compatibility compares the selected births and saved
retirement stamps. At a guarded cut, the recorded captures and the
earlier births in each word give the two sources of retirement chronology.
These are admission conditions for the repaired claim.

The proof uses a stamped registry at each cut and compares the resulting
tables. It derives that observation across distinct probes by first
transporting one fixed order and then exchanging the words. The checked
examples exhibit failures of the printed claim and of a check limited to
the immediate head. The saved-inverse example compares
probes with identical tables and a different set of present names.

### Canonical existence and the exchange construction

Definition 49 on p. 32 fixes a set of fiber names. Its paragraph on
name atoms describes freshness relative to names currently in use, and
Definition 52 on p. 35 refers back to the O-Insert freshness premise.
These clauses and Theorem 80 on p. 54 give no unbounded-supply hypothesis.
The finite-name case therefore belongs to the literal scope of the
statement.

The statement of Theorem 80(1) on p. 54 asserts existence of a sequence.
Its proof constructs that sequence by adjacent exchanges and attempts to
make episodes contiguous. The interleaving example shows why the repaired
candidate must allow activations to interleave. The checked amendment
chooses a legal schedule in the fixed name set of Definition 49. Candidates
keep the full surviving addressed input. Commands move earlier through
actual lifecycle steps until stopped by the birth of a target or the input's
command order. Actual `Trace.step` proofs enforce release, insertion, and
lifecycle guards at every cut. Priorities use the lifecycle kind and the
actor's recursive birth address. The shared command input determines the
payloads at the insertion positions. Lexicographic minimization therefore
fixes a common addressed event order, while the draws in a witnessing
schedule can vary. The endpoint and event-occurrence proofs use the checked
alignment in the larger name set and reflect their results back to the
original name set.

The repaired endpoint relation is an equivalence. When two comparisons
prune the middle registry differently, `VestigeErasures.join` extends
both choices to a common registry. `EndpointAgreement.trans` transfers
the extra erasures through the two renamings and composes the remaining
observations. Every transferred erasure still checks the removal guard
and child provenance. Every finite registry has a unique fully pruned
result under those guards. `endpointAgreement_iff_normal` characterizes
endpoint agreement by the projected comparison of those results.
`Canonical.compare_original_endpoints` uses this
equivalence to compare original endpoints through equal-length canonical
survivors with the same addressed input. It matches the survivor cuts
directly in the original name set. `Canonical.compare_saved_replays`
uses the same cut renaming to compare every prefix of the actual saved
words and derives that each word is defined under partial replay at its
own cut.

## Certified exchanges in the original name set

- The proof constructs the canonical schedule while keeping every
  intermediate history in the original name set. The least order
  reachable by checked guarded exchanges is established separately for an
  individual history, including paths that temporarily increase priority.
  The command-frontier argument handles first pending removals of already
  present targets. `align_pending_command_with_path` records each
  adjacent command exchange and its composed event-stamp map, with a
  proof of exact endpoint and root-command preservation.
  `align_next_activation_with_path` records the corresponding adjacent
  exchanges through a block of other actors' activations, preserving
  recursive birth addresses and endpoint observations.
  `align_command_free_suffix` composes those exchanges over an entire
  command-free suffix. The `Fin 3` example checks such a path with all
  names occupied, without a redraw hypothesis. When the target can run
  all commands first, `align_commands_first` joins the command and
  activation paths and gives their composed event map. A canonical
  candidate whose input has only root commands necessarily puts them
  first. `align_root_commands_to_canonical` therefore gives a canonical
  exchange path for that input in an arbitrary name set.
  `move_waiting_activation_one_step_with_exchange` also records the exact
  adjacent swap across a command. `cross_reuse_with_local_redraw` returns
  the swap after the redraw, together with the unchanged addressed order
  and endpoint agreement from the redraw itself.
  `align_surviving_schedules_with_local_redraw` composes these moves
  and the certified redraws into a `ScheduleAlignmentPath` in the original
  name set. Each redraw records a permutation at every cut, with checked
  event and projected registry transport and preserved birth stamps. The
  permutations agree on names present at the intervening cut and fix each
  external insertion at its event. `align_to_canonical_schedule` realizes the
  canonical addressed order along such a path under the local redraw condition
  for the shared addressed input. `align_to_canonical_without_removals`
  discharges that condition when the addressed input has no removals,
  including when child retirements are interleaved with activations.
  `normalize_without_removals` starts before excision. A removal in the
  surviving command word would have to come from an original event,
  so its absence in the original history suffices.
  `normalize_with_alignment_path` starts from any quiet history, records
  the retained events after episode excision, and returns that path with
  the original root word and endpoint agreement. The resulting execution
  itself satisfies the canonical priority minimum and birth barriers. Its
  endpoint proof composes the observations from excision and the certified
  exchanges directly in the original name set.
  Boundary vacancies suffice
  even if the spare is used by another child inside the interval, provided
  no root insertion at the spare occurs there. The boundary-vacancy
  premise can be restricted to histories with the fixed surviving addressed
  input. Conversely,
  The alignment can also keep a swap beyond the first child's removal.
  `redraw_child_with_swap_interval` permits a later double vacancy or
  the endpoint as the stopping cut, while fixing every intervening root
  insertion. When neither swapped name has a root insertion in the
  suffix, `redrawAtReuseFor_of_suffix_swap` needs only a vacancy at
  the redraw cut. The checked `redraw_past_child_removal` example keeps
  the swap in force through a later child allocation at the spare name.
  The spare is occupied at the original endpoint.
  A redraw can also reassign names to many births at once.
  `replay_with_birth_assignment` extends an assignment to a permutation
  at each event. The assignment must give distinct names to the rows
  present immediately before or after that event, and it must keep each
  external insertion's literal name. The replay preserves the full
  addressed input and the actual saved captures. To cross a removal,
  `redrawAtReuseFor_of_assignments` also checks that the assignment keeps
  prefix actors fixed and leaves the old name vacant just after the
  replacement birth. `redraw_for_exchange_iff_assignment` proves the
  converse. A consistent redraw induces one assignment per birth, since
  the assigned name stays fixed throughout that incarnation. In the
  two-name example, the live root is pinned to 0, the replacement must
  avoid colliding with it, and the redraw must leave name 1 vacant.
  `no_assignment_at_reuse` checks the resulting contradiction.
  For a finite enumeration of names, `findExchangeAssignment` exhausts
  the possible assignments to the bounded stamps. Its correctness
  theorem equates search success with existence of a consistent redraw
  for that particular exchange. The checked search rejects the pinned
  replacement and finds an assignment at an earlier vacancy. The search
  is exhaustive and does not search for a different order of events.

  `no_child_redraw_when_other_names_pinned` proves that a replacement
  birth cannot be redrawn when every other name is still continuously
  occupied by an external insertion. The insertion fixes the name at its
  event, and consistency fixes it through the birth cut.
  `PinnedRedrawExample.no_redraw_at_reuse` refutes the uniform redraw
  hypothesis on `Fin 2` with an actual quiet open history.
  `canonical_exists_with_no_uniform_redraw` checks existence of the repaired
  canonical schedule for that same history in the two-name set.
  `PinnedRedrawExample.no_finish_before_removal` proves there is no legal
  finish from the same pre-removal cut, since both names are occupied.
  `normalize_root_only` starts with the original quiet history and
  needs no spare promise when all explicit commands target roots. It
  proves that excision keeps the surviving input root-only by following
  each command's actual target stamp back to its birth event. Root
  retirements, removals, and reinsertions are allowed.
  A finite name set with more names than birth-capable transitions in
  the input supports the entire checked exchange path. The count includes
  Insert, Iter, Finish, and Divert. Each such transition adds at most one
  row. Excision cannot increase that count, and the addressed event
  permutations preserve it across exchanges and redraws.
  `normalize_with_birth_slot_supply` can therefore pick a spare in the
  original name set independently for each intermediate history.
  `release_history_four_name_supply` checks the bound using four
  candidate names on a seven-transition history with a removal and
  two child allocations.
  `normalize_with_release_supply` gives a second bound based on actual
  lifetimes. Every name that appeared in a history either occurs at the
  endpoint or has an actual removal command. Thus a list covering the
  original endpoint plus one entry per removal is enough to cover every
  intermediate history. Vestige erasure only removes endpoint rows,
  surviving removals inject into original removals, and each exchange
  preserves the endpoint domain up to renaming and the removal count.
  With an exact endpoint cover this bound counts actual births, including
  repeated births at the same raw name.
  `push_commands_to_birth_barriers_with_path` now keeps each guarded
  command exchange. It seeds `exists_least_reachable_schedule`, which
  selects a least legal addressed schedule among candidates reachable
  in the original name set by certified moves. The path preserves
  endpoint observations and addressed events.
  `normalize_to_least_reachable_schedule` composes this path with
  episode excision for an arbitrary quiet history. It keeps the literal
  root-command sequence and compares the endpoint after the permitted
  vestige erasures. `least_reachable_adjacent_order` shows that any
  certified adjacent exchange to another legal candidate already has
  its two events in priority order at a reachable minimum.
  Certified paths can now be traversed in either direction, so they
  can delay an activation as well as advance it. The reversed path
  preserves the exact addressed command word, the addressed events,
  and endpoint observations. `reachable_candidates_iff` proves that
  each starting history in the same exchange class has the same
  candidates.
  `matched_permutations_agree_on_survivors` proves that independent
  birth-stamp matches at adjacent cuts already preserve the assigned
  names of every incarnation that survives the step. A matching removal
  cannot remove that incarnation on only one side. This supplies the
  survivor part of a consistent redraw between equal addressed
  schedules. `consistent_redraw_of_open_events` covers the changing
  boundary by using the successor match for new draws and the
  predecessor match for removals. `schedule_path_of_addressed_order`
  connects any two open quiet histories with equal addressed orders
  and equal addressed commands. Thus `Canonical.reachable_iff` makes
  reachability independent of the canonical witness's raw draws.
  `schedule_path_of_common_input_with_local_redraw` uses this final
  redraw to connect the two supplied histories themselves.
  `schedule_path_of_common_input_with_release_supply` discharges the
  redraw premise when the original name set has more names than the
  source endpoint rows and recorded releases combined.
  The remaining gap is
  exactly equality between this reachable priority word and the global
  canonical priority word, as checked by `least_reachable_word_eq_iff`.
  For a removal preceded by a command-free activation block,
  `pull_removal_through_activations_iff` gives an exact test for
  creating a vacancy at the beginning of that block: the target must
  already be present. The certified path leaves the earlier cuts and
  addressed command input fixed. If the target is absent,
  `birth_blocks_early_removal` locates the allocating activation
  inside the block and ties the removal to that incarnation's address.
  The remaining
  question is whether an alternative exchange path always exists when a
  required redraw is unavailable. If the target order has a vacancy at
  the matched cut but the source is full just before the removal,
  `birth_consumes_matched_vacancy` identifies an intervening birth in
  the source at the corresponding name and gives the birth address and
  uninterrupted residency of the incarnation still occupying it. A full
  cut rules out allocating at that cut after any consistent redraw or in
  any history matching the cut. An exchange path that moves a birth there
  has to change which rows are present first.
  `RedrawForExchange.requires_second_vacancy` proves a necessary
  condition for the redraw strategy. When a removal is immediately
  followed by a birth at the released name, a redraw that preserves the
  preceding labels and leaves that name unused requires a second vacant
  name just after the removal. This applies to arbitrary consistent
  reassignment of the later draws. At a full pre-removal cut, the
  removal creates the sole vacancy, so a legal path must change an earlier
  part of the schedule before attempting that exchange.
  After the final root insertion,
  `redraw_for_exchange_iff_vacancy_without_later_insertions` gives the
  converse. A vacancy just before the removal is sufficient because its
  name and the released name can be swapped through the endpoint. Thus
  the pre-removal vacancy test exactly decides whether this fixed-order
  redraw exists on that suffix.
  `redraw_for_exchange_before_restoration` also handles a later root
  insertion at either swapped name. The construction restores the
  original naming at a cut where both names are vacant before that
  insertion.
  `redrawAtReuseFor_of_restoration_cuts` supplies the local redraw
  premise of schedule alignment when each reuse barrier has such a cut.
  `waiting_reuse_capacity` derives the initial vacancy from the
  actual paired activation at the matched cut. If the source is full
  before the obstructing removal, it identifies an intervening birth
  whose incarnation still occupies that vacancy. The intervening
  birth has a different recursive address from the waiting birth, so
  a full-cut obstruction requires an earlier scheduling difference.
  `align_surviving_schedules_with_waiting_redraw` passes the actual
  matched cut, the waiting child's address, and these capacity facts
  to its redraw premise. The premise is only needed for a reuse reached
  while aligning a pending activation. In the two-name example the
  old uniform premise fails, while the premise indexed at the already
  full cut holds because no matching birth can start there.
  `align_surviving_schedules_with_reuse_resolution` also accepts a
  certified reordering of the unmatched suffix. It can change several
  events at once so long as it preserves the matched prefix and advances
  an activation of the waiting incarnation past the barrier. The proof
  uses the new activation position to decrease the alignment measure.
  The ordinary redraw remains a separate way to discharge the same
  premise.
  `push_activation_through_command_block` generalizes the earlier
  release exchanges to a consecutive block of any length. Every command
  must avoid targeting a name newly created by the activation. Applying
  the same command on both sides cannot introduce a new difference in
  row presence, so this single check on the original cuts suffices.
  `advance_waiting_activation_by_earlier_command_block` uses that
  path to move a block ending in a removal before the preceding
  activation, then advances the waiting allocation. Alignment tries
  this case before asking for a redraw or a different reordering. The
  command word, matched prefix, and waiting birth stamp are preserved.
  `first_command_block_birth_barrier` checks the other outcome of
  the original-cut readiness test. The first failing command is a
  retirement or removal, and its actual target has the birth stamp
  of the activation that would move past it. The preceding commands
  leave that name vacant if replayed before the activation, so no
  legal trace can copy that literal command prefix from the vacant
  cut through the failing command.
  `command_block_can_advance_iff` combines the constructive exchange
  and this obstruction into an exact criterion for executing the
  literal block one cut earlier from the same registry.
  `PinnedRedrawExample.cannot_advance_first_child_commands` checks
  the obstruction on the two-name history.
  `advance_commands_to_first_birth_barrier` executes the entire
  maximal ready prefix by certified exchanges when the full block is
  blocked. The delayed activation ends immediately before the first
  blocked command. Lean checks that it still creates the same
  recursively addressed child, with the birth stamp updated to the
  new cut and the addressed command payload intact.
  `push_commands_to_birth_barriers_from` normalizes all commands in
  a selected suffix by certified exchanges. It keeps the exact prefix
  labels, addressed events, registry, and birth notes through the
  boundary cut. Every activation immediately followed by a command
  in the resulting suffix creates that command's target. The original
  command normalization is the case that starts at cut zero.
  `normalize_suffix_to_match_pending_command` uses this at the
  actual alignment boundary. If the reference's next event is a
  command, the normalized peer must execute the same addressed
  command at that cut. A delayed target in the normalized suffix
  would have been born too late to match it. The theorem supplies
  the next cut agreement, and the complete alignment proof uses
  this path in its command case.
  If both normalized suffixes delay their next command,
  `delayed_commands_wait_for_same_birth` identifies the activation
  immediately before each command as allocating the same recursively
  addressed child with the same component. The proof uses the common
  command rank after the matched prefix. Raw names and birth indices
  may differ.
  `delayed_commands_wait_for_same_allocating_stage` further
  identifies the allocating parent address and stage ordinal on both
  sides. The parents' actual stamps are read from the cuts immediately
  before the delayed commands' target births.
  `addressed_allocation_is_first_pending` proves that when one
  history allocates the required child at the matched cut, the
  corresponding allocating stage is the peer parent's first pending
  activation. Its reloading phase rules out Begin and its stage ordinal
  rules out earlier landing stages. If this activation lies before
  the next peer command, `align_addressed_allocation_before_command`
  certifies the path using ordinary activation exchanges in the
  original name set.
  `align_birth_and_dependent_command` composes these activation
  exchanges with suffix normalization. If the reference already has
  the dependent command immediately after the matched cut's birth,
  the two-event path synchronizes both the allocation and the command,
  extending the cut agreement by two steps without a redraw.
  `align_required_birth_from_matched_cut` finds the peer's first
  remaining command from the shared input and normalizes its suffix
  to expose the allocating activation. The complete alignment proof
  uses this path when its reference has a birth followed immediately
  by a command targeting that newborn incarnation. This local birth
  witness suffices without normalizing the reference suffix.
  `newborn_command_excludes_immediate_peer` rules out the peer
  executing the command at the matched cut before the birth.
  `align_required_birth_before_delayed_command` removes the
  adjacency requirement when this is the reference's first remaining
  command. It advances the command across the intervening activations
  in a prepared reference, then uses the matched birth to align the
  peer. The certified peer path matches the original reference through
  the birth, and the complete alignment proof uses it in this case.
  `align_stage_of_parent_needed_by_next_command` also moves an
  earlier activation of that parent. If the reference's next actor
  is the addressed allocator needed by the first delayed command,
  the peer's matching actor must have an activation before its
  matching command. Lean certifies the alignment through the
  command-free peer prefix, including when the pending stage is
  Begin and the allocating stage occurs later.
  `align_required_actor_from_matched_cut` derives the position
  of the peer's first delayed command from the shared input, after
  normalizing only the unmatched peer suffix. The complete alignment
  proof uses this path when the normalized reference's next actor
  is the incarnation that allocates the target of its first command.
  `align_pending_ancestor_before_required_birth` handles an earlier
  ancestor when its child on the required descendant's address has
  yet to be born. Address provenance identifies the actual allocation
  along that edge and bounds the peer ancestor's pending activation.
  The absence of that birth is checked in the reference prefix and
  transferred to the peer, even if names were reused in the prefix.
  The complete alignment proof now applies this ancestor case
  directly. It uses the first command's common target address to
  choose the corresponding allocation in the normalized peer suffix.
  `Trace.selected_target_requires_provider_finish` identifies a
  separate dependency within a command-free block. For a consumer
  already present, if its selected view is unavailable at the first
  cut but available later, an actual Finish of a provider selected
  at a required key must have enabled it. The proof checks that Begin
  and Iter leave the acting provider unavailable.
  `selected_providers_match_by_starting_reservation` transfers a
  provider dependency across matched activation blocks when the key
  already has a reservation at the matched cut. Each block retains
  that declaration and birth stamp. Ownership and disjointness force
  any subsequent valid target to select that same incarnation.
  `live_reservations_match_if_released` covers reservations created
  after the matched cut as well. If either reservation has a recorded
  removal, equal addressed command input forces both live reservations
  for the key to have the same address in the command-free blocks.
  A smaller release rank would require a removal either inside one of
  those blocks or before its still-live matched reservation. The
  reservation witness can be read from an actual row at a cut using
  `reservation_at_cut`. The case of two surviving reservations needs
  a further argument.
  `Trace.active_row_has_finish` now recovers the actual Finish
  and birth stamp of an active row. `Trace.finished_row_at_cut`
  and `Trace.active_row_survives` carry it to the endpoint with
  its declaration and binding domain intact. These facts expose
  persistent providers through their addressed Finish events.
  `stable_active_endpoint_address` carries these addresses back
  through retained Finish events of exchanges with fixed raw labels.
  `ConsistentRedraw.active_endpoint_address` carries them forward
  through a redraw, together with the active row's declaration and
  stamp. `ScheduleAlignmentPath.open_quiet` preserves openness
  and quiescence across composed paths in either direction.
  `addressed_finish_iff_active` identifies the active birth addresses
  from the addressed Finish events, so
  `ScheduleAlignmentPath.active_endpoint_addresses` preserves those
  addresses across arbitrary certified paths.
  `ActiveEndpoint.unique` identifies at most one row per address.
  `ScheduleAlignmentPath.active_endpoint_payload` compares the
  component and each optional table entry at that row across the path.
  It preserves the binding domain and relates present values under
  the chosen observation. A redraw preserves the table exactly.
  `ScheduleAlignmentPath.available_providers_match` uses this comparison
  to identify the birth address of any available provider of a shared key
  at two cuts of schedules connected by a certified path. The providers
  persist to the endpoints, where disjoint declarations force the match.
  `ScheduleAlignmentPath.selected_providers_match` applies this to the
  providers selected by two valid target views. This covers reservations
  that have become available even when no release records their address.
  `compare_open_endpoints_addressed` obtains the addressed endpoint
  comparison for equal surviving commands by aligning in the extended
  name set. Matching the complete ordered schedule preserves each
  active address, declaration and table, and the subsequent comparison
  along the certified path relates the table values. The lift keeps
  the original birth addresses and binding entries, so
  `selected_providers_of_matching_input` establishes provider identity
  in the original schedules before any original-name exchange path is
  known. `addressed_finish_unique` proves that an active incarnation
  finishes at most once in an open quiet history. Consequently
  `provider_finish_before_peer_target` puts the peer's Finish of the
  same provider strictly before the peer target becomes usable at the
  specified cut and at or after the end of the matched prefix.
  `allocating_parent_target` recovers the allocating parent's
  installed view and valid target from a child's actual birth.
  `active_endpoint_of_installed` carries the parent's declaration
  and address to the quiet endpoint. These give the concrete upper
  bound in `provider_finish_before_peer_child_birth`: a provider
  selected by the same addressed parent must finish strictly before
  the peer allocation. This covers a next command waiting on that
  child even though the command itself requires no provider view.
  `Trace.activation_stamp_through` derives the provider's birth
  stamp from the actual frontier activation and carries it through
  the later Finish. `align_provider_stage_before_peer_descendant_birth`
  turns the Finish bound into a certified exchange path in the
  original name set. The relevant allocation can be anywhere on
  the ancestry of the descendant required by the next command.
  If the peer prefix through the required Finish is command-free,
  the path advances the provider's next stage and extends the
  matched cut. This handles a provider dependency of an ancestor
  needed by the next command. When both normalized suffixes wait on
  that command, `align_provider_stage_before_delayed_command`
  derives the shared child address, the reference parent's birth
  stamp and the peer's command-free prefix from the actual commands.
  The remaining case premise identifies the frontier actor as a
  provider selected by the reference allocating parent.
  `addressed_finish_lt_of_provider_chain` orders the actual Finish
  events along any nonempty chain of active endpoint provider edges.
  Each edge uses the actual selected binding at the consumer's
  Finish and disjoint declarations identify its provider.
  `peer_finish_of_provider_chain` transports this order across
  equal surviving addressed commands, and
  `align_provider_chain_before_peer_finish` gives a certified
  exchange when the downstream Finish is in the peer's command-free
  prefix. `addressed_finish_lt_of_provider_chain_at_installed`
  gives an earlier bound at an installed consumer's actual target.
  `align_provider_chain_before_peer_descendant_birth` applies that
  bound to the allocating ancestor of a required descendant and
  advances the upstream provider within the original name set.
  The allocation supplies the bound even if the ancestor's own
  Finish lies beyond the next command.
  `align_provider_chain_for_next_command` starts with the
  reference's actual next command. It normalizes just the peer
  suffix, rules out an immediate command at the matched cut,
  locates the shared delayed birth and composes both certified paths.
  `finish_of_activation` derives the pending Finish and birth
  address from the frontier activation, so the chain exchange
  needs no separately supplied Finish. In the direct case
  `endpoint_provider_of_installed_target` derives the chain's
  single edge from the allocating parent's actual lookup.
  `delayed_begin_provider_edge` recovers a prerequisite even
  before the consumer installs a view. If the consumer is already
  present but has no valid target at the beginning of a foreign
  activation block, the target selected by its later Begin
  identifies an actual intervening provider Finish. The proof
  records the consumer and provider birth addresses and produces
  the corresponding endpoint provider edge.
  `disabled_allocating_parent_provider` recovers the parent's
  opening from its actual allocation and derives the provider edge
  when the parent is present but disabled at the starting cut.
  `provider_chain_to_ready_or_birth` repeats this argument along
  strictly earlier Finishes. It constructs a dependency chain back
  to an actor with a valid target at the starting cut or to one
  absent at that cut. `allocation_before_unborn_activation` uses the
  live stamp at that actor's later activation to identify the actual
  earlier child allocation within the block. The mixed search
  `activation_prerequisites_to_ready` follows both provider Finishes
  and child allocations. It ends at an actor with a valid target at
  the starting cut and records a chain of actual prerequisite cuts.
  `ActivationPrerequisite.peer_chain` transfers the mixed chain
  backwards from the peer's corresponding final actor. Provider
  edges use the peer activation's actual target, including Begin.
  Birth edges use the recursive address and its allocating ordinal.
  Both stay after the matched prefix. When the reference frontier
  itself lies on such a chain and the peer has a command-free
  window to the final actor, `align_frontier_of_mixed_prerequisites`
  gives a certified first exchange within the original name set.
  `align_mixed_prerequisites_for_next_command` derives that peer
  window from the actual next command. It normalizes only the peer
  suffix, locates the same addressed birth and its requested
  ancestor allocation, and composes normalization with the
  mixed-chain exchange.
  `pull_first_ready_activation` chooses the first actual stage
  of a ready actor in a command-free block and moves it to the
  starting cut. `align_ready_prerequisite_in_both_histories`
  searches back from matching downstream actors and uses this
  exchange to choose a common first step, allowing both histories
  to move. `align_next_event_with_pending_command` normalizes both
  suffixes. It either aligns the immediate command or derives the
  matching downstream allocations from the shared delayed command.
  `align_open_histories_in_original_names` iterates this construction
  and aligns any command-free tail. Any two quiet open survivors
  with equal addressed commands therefore reach the same addressed
  schedule by certified paths within the original name set, without
  a spare-name bound. `path_of_same_addressed_schedule` joins
  those histories by a consistent redraw. The shared command
  word forces their literal root insertion names to agree at
  every matched insertion. `connect_open_histories_in_original_names`
  composes that redraw with the first exchange path and the
  reverse of the second. `canonical_path_in_original_names`
  reaches the globally canonical word, and
  `normalize_to_canonical_schedule` returns this path from the
  open reduction of the original quiet history.
  In the pinned-name case, `pinned_reuse_vacancy` further shows that the
  name available at the matched cut is either taken by the very
  incarnation targeted by the removal, which must have been born after
  the matched cut, or by a specific intervening external insertion.
  `Lifetime.release_before_reuse` derives the exact earlier removal and
  its target stamp from the two incarnations at a shared name, independently
  of any shared provision key. `addressed_release_before_reuse` locates
  the release in the addressed command prefix before either a child birth
  or a root reinsertion. `shared_release_before_reuse` identifies the
  same release at the same cut in a matching addressed prefix, even when
  the histories use different raw names.
## Proof dependencies and implementation obligations

The [lemma inventory](PAPER_CORRESPONDENCE.md) maps all 16 numbered v1 lemmas to their
checked statements and repairs. The following proof dependencies explain
which hypotheses come from execution and which belong to the amended
statements.

| Lemmas | Discharged by the checked proof | Retained premise or interpretation |
| --- | --- | --- |
| 32, 35, 38, 39, 41 | [Context](../proofs/Cordis/Results/Context.lean) checks closure of fixed words under the generators, lifting through maps and iterators, the invariant of reachable saved accumulators, and both independence clauses. | Context tests express fixed-word equivalence. Partial operations used to compare separate captures require operation respect and exact recovery. The fixed-word and unrestricted-accumulator counterexamples check the boundaries. |
| 57, 59, 60 | [MediatedRoutes](../proofs/Cordis/Repairs/MediatedRoutes.lean) derives entry scopes for actual successful runs. [TypedRegistryFrame](../proofs/Cordis/TypedRegistryFrame.lean) checks the fields across labeled steps. [ScopedEquation54](../proofs/Cordis/Repairs/ScopedEquation54.lean) derives the two directions of step comparison and [ReplayBindingDomains](../proofs/Cordis/Repairs/ReplayBindingDomains.lean) derives defined saved words from actual provider and binding histories. | The component grammar and operation contracts determine which typed callbacks enter the comparison. An actual mixed run writes a foreign key, allocates a child and publishes its own key. The example also checks the selected continuation and partial rollback. [ScopedProgramExample](../proofs/Cordis/Repairs/ScopedProgramExample.lean) |
| 61, 66, 67 | [Lemma61](../proofs/Cordis/Repairs/Lemma61.lean) transports all nine rules. [Lemma66](../proofs/Cordis/Repairs/Lemma66.lean) derives the historical scopes and follows actual allocation and capture payloads. [EntangledCleanupBoundary](../proofs/Cordis/Repairs/EntangledCleanupBoundary.lean) derives the guarded frozen-map cases and checks the strict-execution counterexample. | A fixed program needs agreement on continuations selected by renamed child outcomes. Cross-allocations require distinct draws and compatible reservations. The observational square for Lemma 67 uses the missing-binding identity convention. |
| 62, 78, 79 | [VestigialRestore](../proofs/Cordis/Repairs/VestigialRestore.lean) checks the restoration guards. [GuardedOpenExchange](../proofs/Cordis/Repairs/GuardedOpenExchange.lean) and [GuardedEpisodeExcision](../proofs/Cordis/Repairs/GuardedEpisodeExcision.lean) derive command provenance and identify the removed incarnation's opening and closing steps. | Erasure requires vestige guards, and exchange requires the corresponding rule guards and typed interference conditions. A checked excision removes a child and preserves a later live binding at the reused name. [GuardedEpisodeExample](../proofs/Cordis/Repairs/GuardedEpisodeExample.lean) |
| 75, 77 | [SupportLinearization](../proofs/Cordis/Repairs/SupportLinearization.lean) checks the restricted support recursion and gives the active order at a quiet endpoint. [SupportLinearizationExample](../proofs/Cordis/Repairs/SupportLinearizationExample.lean) exercises the proof on a nonempty provider and consumer. | The repaired support result assumes rooted insertion and restricted acyclicity for uninstalled dependencies. The active-support conclusion uses provision totality. |
| Theorem 80 | [GuardedCanonicalSchedule](../proofs/Cordis/Repairs/GuardedCanonicalSchedule.lean) preserves the root word through excision and reaches the global addressed order. [GuardedConfluence](../proofs/Cordis/Repairs/GuardedConfluence.lean) compares original endpoints via the certified path and allowed vestige erasures. The [finite-name fixture](../proofs/Cordis/Repairs/StagePriorityExample.lean) checks both canonical paths with all three names occupied at the endpoints. | Endpoint confluence compares equal surviving addressed commands under the typed operation and continuation contracts. The source and both canonical paths use the original name set. |

- The paper-wide audit of amended statements, inherited hypotheses, and
  non-vacuity. All 16 lemma statements have been inventoried against v1.
  For Lemma 67, `lemma67_on_trace` proves all three clauses for the native
  typed trace and its frozen maps, with explicit domain closure. An audit
  for repaired guarded replay is checked in
  [EntangledCleanupBoundary](../proofs/Cordis/Repairs/EntangledCleanupBoundary.lean).
  The identity clauses (1) and (3) follow from guarded reachability and
  the selected frozen map. For clause (2), `guarded_clause_two` uses the
  application selected by the actual guarded step and compares both orders
  of the guarded word and the revision, with the paper's identity convention
  at an absent binding. The proof uses each slot's history from the guarded
  trace. Child birth tests may change retirement flags, while the replay
  preserves which rows exist and has the same effect on table values for
  every choice of birth tests. The six-step guarded trace exhibits the
  absent-binding obstruction if clause (2) is strengthened to require two
  successful strict applications. The implementation connection still needs
  the typed value and callback interpretation and surviving addressed-input
  equality for the two histories compared. The accepted-record bridge
  derives token-to-birth correspondence under the host identity contracts.

`CordisRuntime.journal_entangled_identity_cases` instantiates clauses
(1) and (3) on a checked cut and proves that the selected map is the
identity under their overlap and phase premises.
`CordisRuntime.journal_entangled_table_square` instantiates guarded
Lemma 67(2) on a checked journal cut. It uses the selected proposal's
rule and the actual recorded registry and capture word. It inherits the
lemma's distinct-actor and separated-provider premises and the
missing-binding identity convention. For actual saved rollback words,
`accepted_journal_discharge` separately proves that the strict runtime
evaluator succeeds at every accepted cut and yields the guarded replay
registry, including after name reuse. `accepted_journal_discharge_prefix`
checks the same property for each prefix. The journal example evaluates
two prefixes and checks that the first preserves the root provision
and the next clears it. The extended journal removes the first child,
inserts a replacement root with the same name, and unloads the old parent.
The checker accepts that unload, clears the parent's provision, and
leaves the replacement row intact. It rejects an external retirement
request naming the previous child's birth. When the replacement then
activates and the journal settles, the checked canonical survivor retains
the literal root command word, including the replacement's insertion.
The normalization certificate also proves that the history strictly
shortens when it has a closed episode. The accepted reuse fixture
checks this strict inequality using its Unload event.
`journalRoots` computes this word by classifying each command against
the pre-command registry recorded in the journal.

The companion executable checker has its own accepted-journal theorem,
`CordisRuntime.validated_trace`. It recovers the exact guarded event at
each accepted proposal with that proposal's pre-registry from the journal
prefix, alongside the registry, birth stamps, and capture words at every
cut. `CordisRuntime.journal_addressed_target` identifies the birth
supplied by an accepted retire or remove request with the recursive
address used in the proof. `CordisRuntime.journal_addressed_input_unique`
proves that the original addressed command word is determined by the
journal, independently of the guarded trace witness.
`CordisRuntime.certified_normalization` carries these correspondences
into the canonical normalization proof for accepted quiet journals.
`CordisRuntime.certified_confluence` uses the runtime language's proved
operation and draw laws to compare final concrete bindings, including
absence, up to a name permutation. The caller still establishes equality
of the addressed commands that survive excision in the two journals.
The executable `noUnloads` scan is equivalent to the absence of closed
episodes in a reconstructed journal. When neither accepted journal
records an Unload,
`CordisRuntime.certified_confluence_without_unloads` derives that no
episode closes and compares the original addressed command words directly.
`journalInput` computes those words from recorded proposals. Lean checks
that it gives the same component payloads and recursive birth addresses
as the reconstructed trace. `sameJournalInput` compares those sequences
with an executable Boolean test that Lean proves equivalent to equality
of the addressed input. It compares the required and provided keys as
sets and keeps the entry code and target address exact.
`CordisRuntime.JournalExample` checks two accepted journals whose child
draws differ. Each retires the addressed child and retains its root's
observable integer provision. The confluence theorem applies to that pair.
`CordisRuntime.pruneVestiges` computes the fully pruned registry using
the checked removal guard. The same fixture checks that pruning removes
the retired child and leaves the original root row. The endpoint theorem
reduces comparison to projected agreement on the computed results.

## Public sources and implementation coordination

[ONLINE_REVIEW.md](ONLINE_REVIEW.md) records the public check on 2026-11-15.
The PDF retrieved on that date matched the v1 source digest. The third-party DGamma
Idris development discusses overlapping inverse-observation, name-reuse,
deletion and provision-barrier problems, while leaving confluence unfinished.
It uses an earlier draft's numbering and some different modeling assumptions;
its reports are not substituted for our kernel checks or attributed to the
paper's authors.

The implementation history contains regression cases for stale generations
(`89e8c47d`), incarnation-aware command barriers (`0f59de5a`), child
allocation between parent stages (`8610ebc`, `cc11b1f`), and interleaved
episodes (`f227705`). The explicit scheduler admits retirement and removal
between landings. The automatic host tries lifecycle steps before pruning,
which can prevent the second birth under its scheduling policy.

We also ran the two raw-child-command schedules against the current explicit
Clojure engine at `a4b10f5b` using the same injected draws `[2, 3]`.
Both executions passed its quiescence check and left child 3 with exactly
the predicted distinct tables. The executor's `retire` and `remove-fiber`
resolve a supplied ID against the current registry. A retirement saved by
`instantiate` instead checks the child's captured identity token.
`runtime/retire!` accepts an ID, while `runtime/install!` settles under the
host lock and `revise!` accepts only root handles. The explicit schedules
establish the rule-engine result. The automatic host has a different
scheduling API, and this pair of histories has not been verified through
that API or added to the implementation's Lean oracle.

Implementation commit `9125e5b3` documents the mapping to the explicit engine,
Lean adapter, and automatic host. It reports that the engine checks individual
rule guards and ties saved child retirement to its captured incarnation. The
automatic host serializes lifecycle execution and pruning. Its Lean adapter
connects admitted executions to indexed traces under callback and cleanup
assumptions.

[CordisImplementationBridge](../proofs/bindings/integration/CordisImplementationBridge.lean)
typechecks with both Lean projects. `guarded_from_live_history` takes the
source-linked Lean history and uses the implementation's actual recorded
commits to build a companion guarded trace. Root-only insertion follows from
the recorded source event. Each original actor, rule, registry cut, and
birth annotation is accounted for at the same accepted index. The theorem
requires matching primitive and continuation interpretations and evidence
that reached committed primitives succeeded. At unload, it only requires a
matching birth stamp when a saved retirement names a currently unretired row.
An absent or already retired target gives the same result under either
cleanup interpretation. The current projection keeps the implementation's
raw value type. Theorem 80 additionally requires the dependent typed scalar
interpretation and its operation laws, and equality of the addressed commands
that survive episode excision. [Running the bridge check](../proofs/bindings/integration/README.md).

The bridge also checks `indexed_entangled_table_square` for Lemma 67(2).
At a represented cut it identifies the application by the accepted
implementation rule and actor and uses the companion word built from those
same indexed commits. Each projected binding is exactly the implementation
model's binding. The two rollback orders compare completed paper maps
under the coeffect contracts and missing-binding identity convention.

At the executable inverse boundary, `source_retire_at_birth` proves that
the source identity test matches the paper birth test under an injective
truthy identity interpretation and a matching host comparator.
`source_retire_after_reuse` reads the identity stored by the actual child
overlay and proves that the old retirement preserves the pending edits
and world. `source_unload_birth_replay` lifts this to an entire successful
unload whose raw tokens and guards agree with their stamped captures,
preserving the reached callback interpretation.
`scheduled_unload_birth_transition` projects the entire accepted commit,
including the Inactive edit, to a guarded paper unload. It derives the
position-wise token pairing from agreement of the saved-word projections.
`source_stack_birth_guards` derives the identity-test agreement and the
live-target premise from allocation records for the saved occurrences and
the current identity fields. It also covers a tokenless root at a reused
child name. `guarded_of_accepted_cuts` assembles the companion history
from labeled non-unload steps and direct guarded unload endpoints. The
raw history now supplies the accepted snapshots, their source events,
saved preparations, and checked capture replays through `accepted_records`.
`AcceptedRecords.retirement_allocation` proves that the recorded retirement
identity is the identity from the checked child allocation and its row edit.
`AcceptedRecords.retirement_identity_at_commit` traces it through the actual
commit and proves that it is in the accepted output rows.
`committed_unload_identities` derives identity-field preservation at
unload directly from the raw cleanup patch invariant, including skipped
stale retirements. `committed_unload_foreign_field` also preserves the
foreign phase and literal raw accumulator through the commit. `committed_forward_retains_identity` checks identity
preservation at all previously present names during a forward commit.
`retained_identity` carries that identity through an entire retained
raw interval, including preparations, orchestration, and guarded cleanup.
`AcceptedRecords.current_identity_of_retained_birth` identifies the final
raw token with the allocation's captured token when the accepted suffix
retains the name. It derives raw retention across skipped events.
`AcceptedRecords.current_identity_at_stamp` obtains retention from the
guarded prefix's live birth stamp and matches the corresponding accepted
index to the live raw identity when that record carries the child token.
`committed_forward_birth_identity` derives the child edit and its identity
from a forward commit that creates the row and checks its exact saved
retirement. `AcceptedRecords.child_birth_records` connects the saved
token and the installed identity to that accepted record.
`AcceptedRecords.stamped_retirement_origin` selects the record by the
guarded capture stamp and derives that child's birth across its cuts.
It derives the forward rule at the creating event from the guarded
transition and rules out a raw abort using its empty edit.
`paired_capture_provenance` gives position-wise provenance from
synchronized stack updates, and `AcceptedRecords.paired_push` checks
a push from the actual captured source token. `raw_saved_pairs` derives
the positional pairing at a represented cut by decoding the raw stack
in order and filtering Unit from the stamped stack.
`AcceptedRecords.registry_cuts` connects consecutive accepted cuts using
raw row equality across ignored events. The recognized labels of
ordinary commits follow from the source commit interpreter, including
the landing rule expression. `guarded_from_accepted_records` supplies
the full guarded trace from the local step interpretations and verifies
root-only insertion from the recorded source event.
`accepted_command_step` derives the three orchestration rules directly
from represented source rows and the recorded event.
`accepted_begin_step` derives Begin from the saved preparation and actual
commit using the source naming and inactive-stack invariants.
`accepted_leave_step` derives Leave from the checked commit, the installed
view, and the source ownership and disjointness invariants.
`accepted_forward_step` checks Iter, Finish, and both Divert cases against
their normalized decoded endpoints. `normalized_saved_words_agree`
relates the stamped logical words to the normalized ones and
`lift_normalized_unload` lifts guarded unload through this normalization.
`guarded_of_normalized_cuts` now constructs the full guarded trace with
normalized representatives at every cut. It uses the actual guarded
prefix to specify unload annotations. The raw-history proof still needs
to supply the snapshot invariants, successful committed primitives, and
allocation identity records. `guarded_from_accepted_records` now supplies
all non-unload normalized transitions from the accepted records under
those snapshot and prepared-stage assumptions. For a committed landing,
`prepared_landing_succeeds` and `lifted_landing_succeeds` derive primitive
success from the actual callback and selected draw, and transport the
fact through normalization. `lift_accepted_abort` lifts the recorded
abort branch directly and preserves the full saved word. Neither form of
Divert needs a separately supplied success argument. The guarded prefix
now derives ownership and disjointness at live cuts. The raw history
derives name uniqueness at live cuts and saved preparations. The remaining
representation and preparation invariants, and guarded unload host contracts, remain source-history obligations.

Implementation commit `718507f5` records both allocation orders and the
adapter theorem `prepare_both_birth_orders_iff`. Its explicit engine enforces the
name and child-provision checks after either first birth. The automatic host
prepares each step after committing the preceding one. When the two children
reserve the same realm, the second allocation raises a setup error, undoes
that parent's earlier actions, and leaves that parent failed and inactive.
The adapter theorem fixes the draws and inherited declarations.
Reordering the callbacks that produce those inputs remains a separate proof
obligation.

The accepted-record bridge derives each guarded unload transition from the
recorded scheduler commit. It constructs `GuardedUnloadOperands` from the
actual prefix, pairing raw saved tokens with guarded captures and deriving
the live identity field from the current birth stamp. The remaining host
contracts cover truthy allocations, distinct identities across births at
the same name, correct identity comparison including missing fields, and
agreement for reached inverse callbacks. A common raw-event input contract
supplies represented rows and named preparations for all accepted rules.
Begin still needs the inactive accumulator invariant. Leave and forward
commits still need ownership, disjointness, and an installed view at the
preparation cut.

The typed runtime bridge now constructs a complete typed guarded trace
from a raw trace under the program interpretation contract. For two quiet
represented runtime endpoints, it applies checked episode excision and the
repaired confluence theorem under equality of surviving addressed commands.
The resulting comparison reads raw runtime bindings under a common name
permutation and interprets each present value at its key.
