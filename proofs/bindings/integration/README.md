# Cordis implementation bridge

The companion Lean calculus and the implementation both define modules under
`Cordis`. The check builds the implementation's actual
`Cordis.PaperLiveTrace` and compiles a temporary copy of the companion modules
under `PaperCordis` so Lean can load both definitions. Each project keeps its
own source. The bridge is checked with `--trust=0` and a transitive axiom audit.

```sh
proofs/bindings/integration/check /path/to/rodeo-harness/formal
```

The check passed against implementation revision `718507f5`. The bridge
audit checked 464 declarations, including 326 theorems, with standard Lean
axioms alone.

See [CordisImplementationBridge.lean](CordisImplementationBridge.lean).
`guarded_from_live_history` starts from the implementation's
`PaperLiveHistory.History` and `PaperLiveTrace.create_indexed_commits`.
It derives root-only insertion from the recorded source event, preserves
actor and rule labels at every real step, and builds the companion's
birth-stamped annotations directly from the projected cuts. The projection
preserves component declarations, parent links, tables, retirement flags,
phases, and saved words. The ordinary quiescence predicates also agree.

For repaired Lemmas 75 and 77, `guarded_cut_runtime_support_of_quiet_query`
takes the implementation's checked `quiet?` result and concludes directly
on `PaperLiveSupport.Solution` and `PaperLiveSupport.Active` for the actual
source rows. The guarded trace supplies ownership and disjointness even
after unload and name reuse. Dropping unit captures during accumulator
normalization preserves the support equation and restricted dependency
relation. The theorem still takes row representation, naming, installed
views, ordinary failure-free rows, provision totality, and restricted
acyclicity on the visible registry as premises. It requires no typed
interpretation of the stored values or operation callbacks.

For Lemma 67(2), `indexed_entangled_table_square` uses the accepted rule
and actor at a represented implementation cut. Its two completed paper
maps start from the projected source registry and use birth stamps from the
indexed commits. `registry_tableAt` checks that projection preserves the
actual source binding at every key, including absence. The square assumes
the paper's coeffect contracts and uses its identity convention at a missing
binding. The source history supplies the accepted cut for the comparison of
those counterfactual paper maps.

`interpreted_orchestration_input` proves that a raw guarded history and
its typed interpretation agree on the entire addressed command word
before episode excision. It derives the birth stamps from row presence
and transports root ordinals, parent addresses, and allocating stage
ordinals across the value interpretation. `interpreted_quiet_runtime_trace`
returns this equality with the typed trace and binding representation.
The endpoint theorem supplies both equalities to the caller's proof
that the commands surviving excision agree across the two histories.

For root-only orchestration, `runtime_tables_of_root_only_guarded_histories`
compares the source binding readers from equality of the original literal
root-command words. The represented histories may contain unloads or reuse
names. `guarded_root_only_iff_source_parents` characterizes the root-only
premise using the target row's parent field at each actual retirement or
removal. The theorem still requires the guarded source projection, typed
program interpretation, and coeffect and child-continuation contracts.

`runtime_tables_of_schedule_path` compares the original source
binding readers whenever there is a certified path between their typed
reductions. It transports endpoint agreement across both certified
vestige erasures and the original table representations. The theorem
uses the supplied path directly, so it requires no fresh-name supply
or additional coeffect laws for the comparison itself.

`normalize_canonical_from_runtime` starts with one represented quiet
runtime history. It interprets the recorded events, excises closed
episodes, and supplies a certified path to the globally canonical
schedule in the original name set without a spare-name bound. It
requires the typed program interpretation, child-draw continuation
agreement, and the coeffect contracts. The resulting history keeps the
recorded literal root commands. Its endpoint tables agree directly
with the original runtime binding readers under the typed observation
and name permutation. The witness is a schedule in the guarded paper
model. A source-level execution of the reordered schedule still
requires a host replay proof.

`guarded_pull_source_removal_iff` checks the decoded source rows before a
command-free activation block. If the row targeted by the next removal
is present there, the guarded model has a certified exchange path that
advances the removal and frees the name after that cut. The path keeps
the represented prefix and the ordered addressed commands. The result
uses the source cut's row presence and the existing guarded projection.
It certifies a paper-model schedule from those cuts. Replaying that
schedule through the implementation's host callbacks requires a
corresponding source execution argument.

`runtime_tables_of_open_guarded_histories` compares the original runtime
bindings when the raw guarded histories are quiet, have no closed episodes,
and have the same addressed commands. The bridge derives that the typed
histories have no closed episodes using `interpreted_closed_episode_iff`.
That theorem identifies the same actor and the same opening and closing
cuts for each closed interval in either representation. The representation
and coeffect contracts still apply.

`committed_forward_raw_push` checks that an ordinary committed push prepends
the exact prepared token to the raw accumulator. Its input reader also
handles the first push onto an empty accumulator.
`committed_forward_synchronized_push` uses agreement with the normalized
output stack to identify that token’s decoded inverse with the new stamped
capture, while retaining the original token and its opaque payload.
`accepted_landing_capture` recovers the exact capture event from an accepted
landing and agreement of its before and after stacks with the stamped push.
The checked commit rules rule out stack growth when the preparation has no
inverse. `AcceptedRecords.capture_of_filtered_push` derives the stack
alignments from the guarded trace and its normalized endpoints, and recovers
the source event and preparation from the accepted history.
`AcceptedRecords.capture_history` then recovers the exact capture commit
for every paired token in a represented history cut. It derives the raw
empty case and the landing push, and uses `accepted_stack_stable` to derive
literal raw stack preservation on all stable steps.
`guarded_growth_is_forward` restricts stack growth to Iter, Finish, and
Divert, and the history proof uses that result to identify an accepted
commit. `accepted_growth_lands` proves that an aborted preparation
preserves the saved stack and therefore cannot account for growth.
The history proof derives capture provenance using the represented cuts,
normalized endpoints, and named preparation sources. It applies to any
guarded prefix of the accepted records, so the proof can run at the input
cut of an unload before its guarded transition has been constructed.
For a saved retirement, the history proof also identifies the exact raw
identity field at the capture's stamped cut. `retirement_token_truthy`
derives token truthiness from the runtime allocation contract.
`recordedBirthIdentityAt` includes an identity only when its name was absent
before the accepted cut. The guarded capture proof establishes that absence
and returns the exact token in this restricted lookup. `AcceptedRecords.live_birth_identity` checks the live lookup at the endpoint
of a represented accepted history, including absence and tokenless roots.
`AcceptedRecords.live_birth_identity_before` applies the equation at the
input of an accepted commit, preserving the preparation and any other
ignored events. It reads the current stamp from the guarded prefix and
the corresponding identity from the whole accepted history.
Uniqueness across distinct births still depends on the host's allocation
freshness.
`committed_forward_stack_stable` discharges literal preservation for
ordinary forward landings, including other actors' accumulators.
`accepted_unload_stack_update` derives the exact raw stack update from an
accepted unload and its logical endpoint. It preserves every other actor’s
raw stack and clears the unloading actor’s selected stack.
`accepted_command_stack_stable` discharges literal preservation for accepted
insertion, retirement, and removal when the decoded word stays unchanged.

Admission still requires the source adapter's callback and cleanup contracts.
The bridge checks which rules landed a primitive, including the landing case
of Divert, and requires successful evaluation at those source cuts. It also
requires that each saved retirement aimed at a present, unretired row
matches that row's recorded birth. The cleanup proof derives equality when
the target is absent or already retired.

`source_retire_at_birth` connects the executable source guard to the paper
birth test when identities represent stamps injectively at the selected
name, the encoded identity is truthy, and the host identity predicate
recognizes those tokens. `source_retire_after_reuse` uses the actual child
overlay to show that an old retirement at the reused name preserves the
pending edits and callback world.

`source_unload_birth_replay` extends the comparison to a complete
successful unload. It keeps every reached callback and drops only
retirements rejected by the runtime identity guard. Its inputs pair each
raw token with its stamped paper capture and require each runtime test to
agree with the corresponding birth test. `scheduled_unload_birth_transition`
uses the real preparation and commit to select the stack and derive the
unload guards and Inactive phase edit. It pairs tokens by stack position
from agreement of the saved-word projections. `source_stack_birth_guards`
derives both guard premises from the allocation identities at saved
occurrences and the live identity fields. The identity map is partial:
a root inserted at a former child name has a birth stamp but no opaque
allocation token. Its identity check therefore rejects the saved child
token. `guarded_of_accepted_cuts` assembles the history from ordinary
non-unload transitions and guarded unload transitions. It derives
saved-word agreement by induction and takes the guarded unload endpoint
directly. `accepted_records` extracts the accepted snapshots and event
labels from the raw source history. `AcceptedRecords.source_event` recovers
each record's checked event, saved preparation, and intervening retirement
evidence. `AcceptedRecords.capture_replays` recovers the actual replay of a
recorded capture. `AcceptedRecords.retirement_allocation` identifies
the actual allocation behind a recorded retirement, including the
inherited declaration, opaque identity, and exact child edit.
`AcceptedRecords.retirement_identity_at_commit` proves that the accepted
output rows contain the same token in the child's identity field after the
commit's phase edit. `committed_unload_identities` proves that cleanup
and its phase edit preserve every identity field on represented rows,
including when a stale retirement is skipped.
`committed_forward_retains_identity` proves that a forward commit
preserves every previously present row's identity, even with a
retirement between preparation and commit. `retained_identity` combines
these results across a raw history interval where the row stays present.
It uses represented input rows and named preparation sources and admits
unloads that skip stale retirements. `AcceptedRecords.after_record`
extracts the raw suffix at an accepted index. `AcceptedRecords.retained_name`
uses exact row equality across ignored events to derive raw retention from
presence at accepted cuts. Together they identify the live token at the
endpoint with the captured token from a retained child birth.
`AcceptedRecords.current_identity_at_stamp` derives that retention
from the guarded prefix's live birth stamp and selects the accepted
record immediately preceding the stamped cut. The raw identity field at that index equals the live field, including a
root's absent field. The stamp also identifies the preceding cut where
the name was absent. `AcceptedRecords.before_record` extracts the exact
history prefix at an unload's input, including ignored preparation events.
`committed_forward_birth_identity` recovers the child edit and installed
opaque identity when a forward commit changes a name from absent to
present. It derives the exact saved retirement token for that same
identity. `AcceptedRecords.child_birth_records` connects both facts to
the accepted record of the landing, including a diverting landing.
`AcceptedRecords.stamped_retirement_origin` uses a capture's stamp to
select its accepted source event, derives the child's absence and then
presence across that event, and identifies the raw token it recorded.
It derives the forward rule from the guarded child birth and rules
out an aborted preparation because its empty patch cannot create a row.
The abort exclusion uses represented, named preparation rows.
`AcceptedRecords.paired_push` checks the raw and stamped push at a
recorded capture. `paired_capture_provenance` propagates that provenance
through synchronized stack updates and identifies the source record of
every position at unload, even for repeated child names. The remaining
stack proof must derive the raw updates at all accepted cuts.
`filtered_stack_update` derives the logical cases from the guarded
transition itself. It treats Unit as a preserved filtered word and
derives the exact stamp and token at a non-Unit push.
`raw_saved_projects` shows that decoding maps each selected raw token
in order. `raw_saved_pairs` pairs that raw list with the filtered stamped
word at a represented cut, so a logically cleared word forces an empty
raw stack. Pairing by position at one cut still leaves the history
obligation to track the actual opaque identities across the updates.
For forward commits, `committed_forward_stack` derives the exact push
or unchanged word at the actor, while
`committed_forward_foreign_field` preserves the phase and raw accumulator
of previously present foreign rows. `committed_unload_foreign_field`
checks the same fields through successful cleanup, including skipped
stale retirements. `raw_saved_stable_of_field` turns exact preservation
of the accumulator field into equality of the selected raw token lists
when the projected saved word is unchanged, including the empty-word case.
`committed_identity_stack_stable` derives that preservation through the
actual Begin, Leave, abort, and no-token landing commits.
`AcceptedRecords.registry_cuts` joins consecutive
accepted cuts using exact equality of the raw rows across skipped events,
including a skipped prefix or suffix. The source commit interpreter
supplies every recognized label on ordinary histories. The ordinary
commit condition excludes raised operations and failed cleanup, which
carry separate source labels. `guarded_from_accepted_records` now uses
these cuts to build a companion trace from the local step interpretations.
It derives root-only insertion from each accepted insertion event. The
implementation's normalized registry matches every accepted cut and the
final endpoint, and the accepted actors and rules match exactly. It derives the insertion, retirement, and removal steps
directly from their recorded source events and represented input rows.
It also derives Begin from its saved preparation and commit when the
preparation rows are represented, have unique nonnil names, and satisfy
the inactive-stack invariant. `accepted_lifecycle_commit` identifies the
source preparation, commit result, and returned rows behind an accepted
lifecycle label. Begin and Leave use this result. Leave additionally uses
ownership, disjointness, and the installed view at the preparation cut.
`accepted_forward_step` derives Iter, Finish, and both Divert branches
under the prepared-stage interpretation and snapshot invariants. Its
endpoint uses the implementation's accumulator normalization, which
removes Unit entries. The history constructor uses those normalized
endpoints directly. `normalized_saved_words_agree`
shows that the normalized cuts use the stamped word with only Unit
occurrences removed. `lift_normalized_unload` lifts a guarded unload to
the full logical saved word and preserves the normalized endpoint.
`guarded_of_normalized_cuts` carries these representatives at every cut
and supplies the actual prefix's filtered stamps to the unload premise.
It assumes local normalized transitions, successful committed primitives
on their lifts, and the guarded interpretation of each unload at that
prefix. The accepted-record bridge supplies the non-unload transitions
from the recorded commits under the snapshot and prepared-stage
interpretation assumptions. It derives successful evaluation from the
actual prepared landing and transports that result through normalization,
including for Unit stages. For an aborted preparation, the bridge lifts
the recorded abort branch directly and preserves the entire saved word.
The guarded prefix supplies ownership and disjointness at each live
cut. The raw event history supplies unique names at the live cuts and
at each saved preparation. Representation and the remaining preparation
invariants, including nonnil names, are still premises.

`guarded_cut_binding` identifies each guarded binding with the raw
registry reader at a represented cut. `guarded_cut_comparison_to_runtime`
transports a pointwise table comparison under the same name permutation
to both raw registries, including absent bindings. This checked boundary
is at the companion's raw value type.
`typed_endpoint_agreement_to_runtime` consumes the repaired Theorem 80
endpoint agreement and transfers its observations to raw runtime readers
under a partial interpretation at each key. The representation premises
require interpretation to succeed on every present binding and preserve
absence. `runtime_tables_of_surviving_histories` applies the repaired confluence
theorem to two typed surviving histories, then transfers the endpoint
observation to the original runtime rows. It also proves that the
surviving addressed event lists are permutations of each other. Its
premises include typed endpoint representation, checked erasures and
surviving histories, coeffect and child-continuation laws, and equality
of the addressed commands after episode excision.
`runtime_tables_after_episode_excision` constructs the surviving histories
from the original quiet typed traces and supplies the erasure proofs.
Its addressed-input premise compares reductions that retain original
events and satisfy the checked endpoint conditions.

`guarded_replay_preserves_typed_tables` relates guarded replay at the runtime
value type to replay at the typed scalar representation. Related captured
words preserve table interpretation through every inverse. Each operation
requires the typed partial inverse to be defined on interpreted values and
to agree with the raw result. The retirement guards can differ for this
table-only statement. `guarded_birth_stamps_agree` derives matching birth
stamps from matching name presence at preceding cuts.
`guarded_replay_preserves_typed_retirements` uses a common live birth map
to preserve retirement-field agreement, including across name reuse.
`guarded_unload_interpreted` constructs the typed unload from the raw
guarded unload, aligned captures, component declarations, and installed
views. It transfers the reliance guard and proves agreement of the
output's tables, retirement flags, and installed views. Full typed trace
construction still needs the full forward stage interpretation and
correspondence for the remaining fields. `interpreted_operation_landing`
handles dependency operations. It derives routing from matching declarations
and installed views, reads the typed input from table interpretation, and
constructs the typed landing with the original continuation, an interpreted
capture, and related output tables. Its operation contract gives the typed
call and outcome at the reached input and requires the captured partial
inverse to be defined on values represented by the key interpretation.

At an accepted Unload, `guarded_from_accepted_records` invokes
`AcceptedRecords.guarded_unload_operands` on the actual prefix before calling
`scheduled_unload_birth_transition`. The first proof derives the exact
selected stack and both saved and live identity records. The second
derives the identity tests, matching retirement targets, and the guarded
endpoint. The host contracts cover truthy allocations, distinct identities
across births at the same name, correct identity comparison, and agreement
for reached inverse callbacks. A single raw-event input contract supplies represented live rows and
represented, named preparations wherever the accepted-history proof needs
them. Separate preparation premises cover the inactive stack at Begin and
ownership, disjointness, and installed views at Leave and forward rules.

The remaining forward primitive lemmas interpret Unit, provision, and
allocation. Each preserves the selected continuation and captured inverse.
Provision preserves the relation on the written binding and the rest of
the tables. Allocation transfers freshness and reservation checks to the
typed registry and preserves the actual child name, component, and birth
stamp. Each allocation preserves the bindings on its own side.

`interpreted_capture_advance` carries related capture annotations through
the next cut when both registries preserve the saved word, clear the acting
word, or prepend a related inverse. A push uses the same event stamp on
both sides. The caller supplies the corresponding saved-word update for
each step.

`interpreted_trace_captures` applies this preservation at every cut of
two guarded traces with matching actors and saved-word updates.
`interpreted_unload_stack_update` derives the update at a paired unload
directly from the two guarded unload rules.

Paired commands, phase-only edits, and forward landings now supply the
saved-word update used by the capture proof. The forward case derives
the push from the landing and phase edit, using the actual inverse from
the landing. The phase-only case covers Begin, Leave, and an aborted
Divert when their accumulators agree with the preceding rows.

`interpreted_target_iff` transfers target checks from matching declarations,
retirement flags, provider availability, and binding presence.
`interpreted_begin_step` and `interpreted_leave_step` construct the typed
step from the corresponding raw rule, a matching phase at the actor, and
agreement on the target check. They also derive the saved-word update.

`interpreted_iter_step`, `interpreted_finish_step`, and
`interpreted_divert_step` construct typed lifecycle steps from the raw
rules, a corresponding reloading phase, the transferred target check,
and an interpretation of each reached landing. They derive the saved-word
update. A Divert that aborts preserves the word and uses no landing premise
at that step.

`interpreted_guarded_trace` builds a full typed trace from an original
raw guarded trace and local step interpretations. The constructed trace
keeps the exact raw event at each step. The proof carries the supplied
registry relation and interpreted capture words through every cut.
Matching row presence supplies matching birth stamps, and the trace
supplies saved-word agreement. The local interpretation still has to
construct each typed transition and establish the registry relation and
saved-word update at its output.

`interpreted_command_step` constructs the typed step for the same command
payload. For removal it transfers retirement, inactivity, empty bindings,
and absence of child links. The proof derives the corresponding saved-word
update from the command rules.

`InterpretedRegistry` compares occupied names, declarations, parent
links, retirement flags, phase control, and typed bindings. Stamped
inverse words are related by the separate capture proof. Matched commands,
phase edits, and binding writes preserve this registry correspondence.

`interpreted_registry_replay` preserves the full registry correspondence
when the captures and live birth stamps match.
`interpreted_registry_unload` uses this result to construct an actual typed
unload. It derives the typed phase and reliance guard from the registry
correspondence and returns both registry agreement and the stack update.

`interpreted_registry_trace` uses registry correspondence as the invariant
of the typed trace construction. It now handles all nine rules, including
both Divert branches. `interpreted_registry_lifecycle` derives the matching
phase and target check from the registry relation and preserves that
relation through the phase edit. `interpreted_registry_landing` derives
typed landings, output registry correspondence, and captured inverses
from `ProgramInterpretation`. This contract relates raw actions to typed
actions and the continuations selected by their actual outcomes. At a key
with an interpreted operation, it also requires agreement and definedness
of the captured inverse for values represented at that key.
`interpreted_runtime_bindings` derives the typed endpoint table premise
from an aligned represented runtime cut.

`interpreted_quiet_runtime_trace` supplies a quiet typed trace and its
runtime endpoint binding representation from a quiet raw guarded trace.
Quiescence transfers by the shared phase control and target checks.
The typed trace retains the raw events, registry correspondence, and
capture correspondence at every cut.

`runtime_tables_of_quiet_guarded_histories` composes typed interpretation,
checked episode excision, and repaired endpoint confluence for two raw
guarded histories. Its addressed-input premise ranges over typed traces
with the original events and related cuts, and over their reductions
satisfying the excision conditions. Under the program interpretation
and coeffect contracts, the conclusion compares the original runtime
binding readers under one name permutation.


The canonical normalization bridge consumes
`GuardedCanonicalSchedule.normalization_certificate`. Its named fields carry
the retained events, canonical schedule, path, root word and endpoint agreement.
The three callback obligations are passed explicitly as `OperationContracts`.
This is an API refactor of the existing guarantee and adds no host assumption.
