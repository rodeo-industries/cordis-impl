import Cordis.Repairs.SupportLinearization
import CordisRuntime.Certificate
import Cordis.Repairs.GuardedCanonicalSchedule
import Cordis.AxiomAudit
import Cordis.Repairs.EntangledCleanupBoundary

/-! Discharge the repaired normalization theorem's coeffect and draw
premises for the executable program language. -/
namespace CordisRuntime

open Cordis
open Cordis.Iterators (OptionRel)
open Cordis.PartialCoeffectLifting (Table PartialMap liftMap liftOperation compose)
open Cordis.PartialMapClosure (Preserves generated_preserves)
open Cordis.PartialObservedMapClosure (Maps Commutes option_refl)
open Cordis.PartialCoeffectIndependenceContracts (OperationGenerator tableSetoid)
open Cordis.PartialIterators (Iterator Reach Witnessed stage)
open Cordis.PartialIteratorRelationLaws (YieldRel observe)
open Cordis.PaperEffectEquations (ValueOperationWitness)
open Cordis.PaperObservationEquations (OperationRespects CommutativeKey eq41)
open Cordis.Repairs.GuardedHistory (Trace originalRoots RetainedEvents)
open Cordis.Repairs.GuardedBirthAddresses (orchestrationInput)

def literalEquality (_ : Id) : Setoid Value := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩

private abbrev T := Table (fun _ : Id => Value)
private abbrev observation := tableSetoid literalEquality (fun _ => True)

private theorem literal_tables {a b : T} (related : observation.r a b) : a = b := by
  funext key
  have same := related key trivial
  cases h : a key <;> cases i : b key <;> simp only [h, i, OptionRel] at same ⊢
  exact congrArg some same

private theorem equal_maps (map : PartialMap T) : Maps observation map map := by
  intro a b related
  rw [literal_tables related]
  exact option_refl observation _

theorem recovery : ValueOperationWitness ops := by
  intro _ _ delta before after inverse outcome called
  change Int at delta
  cases before with
  | literal value => simp [ops, shift] at called
  | integer value =>
    simp [ops, shift] at called
    obtain ⟨rfl, rfl, _⟩ := called
    have neutral : delta + -delta = 0 := by omega
    simp [shift, Int.add_assoc, neutral]

theorem respect (key : Id) : OperationRespects ops key (literalEquality key).r := by
  intro _ delta value other related
  change Int at delta
  change value = other at related
  subst other
  cases value with
  | literal => trivial
  | integer n =>
    refine ⟨rfl, ?_, rfl⟩
    rintro left _ rfl
    cases queried : shift (-delta) left <;> simp [queried, OptionRel, literalEquality]

private def shiftTable (key : Id) (delta : Int) : PartialMap T := liftMap key (shift delta)

private theorem shiftTable_compose (key : Id) (first second : Int) :
    compose (shiftTable key first) (shiftTable key second) = shiftTable key (second + first) := by
  funext table
  cases found : table key with
  | none => simp [compose, shiftTable, liftMap, found]
  | some value =>
    cases value <;> simp [compose, shiftTable, liftMap, found, shift, Int.add_assoc]
    exact PartialCoeffectLifting.update_overwrite (Value := fun _ : Id => Value) ..

private def tableOp (key : Id) (delta : Int) : PartialInverseObservation.Operation T Unit :=
  liftOperation (Value := fun _ : Id => Value) key (ops.operation key () delta)

private theorem tableOp_run (key : Id) (delta : Int) (table : T) :
    (tableOp key delta).run table = (shiftTable key delta table).map fun out => (out, shiftTable key (-delta), ()) := by
  cases found : table key with
  | none => simp [tableOp, liftOperation, shiftTable, liftMap, found]
  | some value => cases value <;> simp [tableOp, liftOperation, ops, shiftTable, liftMap, found, shift]

private def head (key : Id) (delta : Int) : Iterator T := stage (tableOp key delta) (fun _ => none)

private theorem head_run (key : Id) (delta : Int) (table : T) :
    (head key delta).run table = (shiftTable key delta table).map fun out => (out, shiftTable key (-delta), none) := by
  change ((tableOp key delta).run table).map _ = _
  rw [tableOp_run, Option.map_map]
  rfl

private theorem head_reach {k : Id} {delta : Int} {current : Iterator T} (reached : Reach (head k delta) current) :
    current = head k delta := by
  induction reached with
  | root => rfl
  | continuation _ input _ _ selected ih =>
    rw [ih, head_run] at selected
    cases shiftTable k delta input <;> simp_all

private theorem head_witness (key : Id) (delta : Int) : Witnessed observation.r (head key delta) := by
  intro current reached
  rw [head_reach reached]
  constructor
  · intro input output inverse tail success
    obtain ⟨result, called, _⟩ := (PartialIterators.stage_success_iff (tableOp key delta) (fun _ => none) ..).mp success
    exact PartialCoeffectLifting.lift_exact (Value := fun _ : Id => Value) _ _ (recovery key () delta)
      input output inverse result called
  · apply PartialIterators.related_coinduction observation.r Eq
    · rintro a _ rfl before after related
      rw [literal_tables related]
      cases called : a.run after with
      | none => trivial
      | some output =>
        refine ⟨observation.refl _, equal_maps _, ?_⟩
        cases output.2.2 <;> simp [OptionRel]
    · rfl

private theorem generators_are_shifts {key : Id} {delta : Int} {map : PartialMap T}
    (generator : PartialMediatedIndependence.Generator (head key delta) map) :
    ∃ offset, map = shiftTable key offset := by
  cases generator with
  | forward reached =>
    rw [head_reach reached]
    refine ⟨delta, funext fun input => ?_⟩
    rw [PartialMediatedIndependence.forward, head_run]
    cases shiftTable key delta input <;> rfl
  | inverse reached input output inverse tail called =>
    rw [head_reach reached, head_run] at called
    cases shifted : shiftTable key delta input <;> simp [shifted] at called
    exact ⟨-delta, called.2.1.symm⟩

private theorem shiftTable_success {key : Id} {delta : Int} {before after : T}
    (success : shiftTable key delta before = some after) :
    ∃ n, before key = some (.integer n) ∧ after key = some (.integer (n + delta)) := by
  cases found : before key with
  | none => simp [shiftTable, liftMap, found] at success
  | some value =>
    cases value with
    | literal text => simp [shiftTable, liftMap, found, shift] at success
    | integer n =>
      simp [shiftTable, liftMap, found, shift] at success
      exact ⟨n, rfl, by rw [← success]; simp⟩

private theorem head_yield_stable (key : Id) (delta change : Int) :
    Preserves (YieldRel observation) (observe (head key delta)) (shiftTable key change) := by
  intro before after applied
  obtain ⟨n, old, new⟩ := shiftTable_success applied
  simp [observe, head_run, shiftTable, liftMap, shift, old, new, YieldRel, OptionRel, equal_maps]

private theorem independent_heads (key : Id) (first second : Int) :
    PartialObservedIteratorIndependence.Independent observation (head key first) (head key second) := by
  apply PartialObservedIteratorIndependence.of_generators observation (head_witness key first) (head_witness key second)
  · intro f g generatedF generatedG
    obtain ⟨a, rfl⟩ := generators_are_shifts generatedF
    obtain ⟨b, rfl⟩ := generators_are_shifts generatedG
    unfold Commutes
    rw [shiftTable_compose, shiftTable_compose, Int.add_comm b a]
    exact equal_maps _
  · intro current reached _ generator
    rw [head_reach reached]
    obtain ⟨delta, rfl⟩ := generators_are_shifts generator
    exact head_yield_stable _ _ delta
  · intro current reached _ generator
    rw [head_reach reached]
    obtain ⟨delta, rfl⟩ := generators_are_shifts generator
    exact head_yield_stable _ _ delta

private theorem operation_generator_shift {key : Id} {delta : Int} {map : PartialMap T}
    (generator : OperationGenerator (tableOp key delta) map) : ∃ offset, map = shiftTable key offset := by
  cases generator with
  | forward =>
    refine ⟨delta, funext fun input => ?_⟩
    rw [PartialCoeffectLifting.forward, tableOp_run]
    cases shiftTable key delta input <;> rfl
  | inverse input output inverse outcome called =>
    rw [tableOp_run] at called
    cases shifted : shiftTable key delta input <;> simp [shifted] at called
    exact ⟨-delta, called.2.symm⟩

private theorem yields_stable (key : Id) : eq41 ops key key () () := by
  intro delta map generated
  refine generated_preserves (relation := Eq)
    (observe := fun table => ((tableOp key delta).run table).map (fun result => result.2.2))
    (generators := fun map => ∃ change, OperationGenerator (tableOp key change) map) ?_ ?_ ?_ generated
  · intro _; rfl
  · exact Eq.trans
  · rintro other ⟨change, generator⟩ before after applied
    obtain ⟨offset, rfl⟩ := operation_generator_shift (key := key) (delta := change) generator
    obtain ⟨_, old, new⟩ := shiftTable_success applied
    simp [tableOp_run, shiftTable, liftMap, shift, old, new]

theorem commute (key : Id) : CommutativeKey ops observation key := by
  intro a b
  cases a; cases b
  exact ⟨independent_heads key, yields_stable key, yields_stable key⟩

theorem draw_insensitive : Repairs.GuardedLandingMatching.ChildContinuations program := by
  intro code _ _ child otherChild
  cases code <;> rfl

open Cordis.Repairs.GuardedCanonicalSchedule (Canonical)
open Cordis.Repairs.GuardedCompleteAlignment (ScheduleAlignmentPath)
open Cordis.Repairs.GuardedConfluence (EndpointAgreement)

/-- Read the event certified by the proposal at a journal position. -/
def journalEventAt (journal : List Proposal) (cut : Nat) : Option Event := do
  let proposal ← journal[cut]?
  check (lastRows [] (journal.take cut)) (cut + 1) proposal

/-- Read the original root command sequence from the checked journal.
Retire and Remove classify their target using the row at that cut. -/
def journalRoots (journal : List Proposal) : List (OrchestrationSorting.Command Id Id Code) :=
  (List.range journal.length).flatMap fun cut =>
    match journalEventAt journal cut with
    | none => []
    | some event => Repairs.LegalHistory.eventRoots (registry (lastRows [] (journal.take cut))) event

theorem journal_roots_match_trace (journal : List Proposal) (trace : Trace program journal.length)
    (events : ∀ i (inside : i < journal.length),
      check (lastRows [] (journal.take i)) (i + 1) journal[i] = some (trace.event i))
    (cuts : ∀ i, i ≤ journal.length → trace.state i = registry (lastRows [] (journal.take i))) :
    journalRoots journal = originalRoots trace := by
  unfold journalRoots originalRoots
  simp only [List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro cut member
  have bounded := List.mem_range.mp member
  have event : journalEventAt journal cut = some (trace.event cut) := by
    simpa [journalEventAt, List.getElem?_eq_getElem bounded] using events cut bounded
  rw [event, cuts cut (Nat.le_of_lt bounded)]

/-- The runtime's accepted quiet journals satisfy repaired Theorem 80(1).
The certified path keeps the original name type without a spare-name
bound. -/
theorem certified_normalization (journal : List Proposal) (accepted : validate [] 0 journal = true)
    (settled : quiet (lastRows [] journal) = true) :
    letI : Setoid Scalar := TypedCoeffectReplay.setoid literalEquality
    ∃ (trace : Trace program journal.length) (length : Nat) (reduced moved : Trace program length) (expand : Nat → Nat),
      (∀ i (inside : i < journal.length),
        check (lastRows [] (journal.take i)) (i + 1) journal[i] = some (trace.event i)) ∧
      (∀ i, i ≤ journal.length →
        trace.state i = registry (lastRows [] (journal.take i)) ∧
        trace.notes i = notes (lastRows [] (journal.take i))) ∧
      RetainedEvents trace reduced expand ∧ Canonical (orchestrationInput reduced) moved ∧
      ScheduleAlignmentPath reduced moved ∧ originalRoots moved = journalRoots journal ∧
      EndpointAgreement literalEquality (registry (lastRows [] journal)) (moved.state length) ∧
      (Nonempty (Repairs.GuardedHistory.ClosedEpisode trace) → length < journal.length) := by
  letI : Setoid Scalar := TypedCoeffectReplay.setoid literalEquality
  obtain ⟨trace, endpoint, _, events, cuts⟩ := validated_trace journal accepted
  have settledTrace := endpoint ▸ quiet_sound _ settled
  obtain ⟨certificate⟩ := Repairs.GuardedCanonicalSchedule.normalization_certificate
    trace settledTrace draw_insensitive literalEquality ⟨recovery, commute, respect⟩
  exact ⟨trace, certificate.length, certificate.reduced, certificate.result, certificate.expand,
    events, cuts, certificate.retained, certificate.canonical, certificate.path,
    certificate.roots.trans (journal_roots_match_trace journal trace events (fun i bounded => (cuts i bounded).1)).symm,
    endpoint ▸ certificate.endpoint, certificate.shorter⟩

/-- The birth supplied by a checked retire or remove request is the
birth at the pre-command cut, even if the raw name has been reused. -/
theorem journal_addressed_target (journal : List Proposal) (trace : Trace program journal.length)
    (events : ∀ i (inside : i < journal.length),
      check (lastRows [] (journal.take i)) (i + 1) journal[i] = some (trace.event i))
    (cuts : ∀ i, i ≤ journal.length → trace.notes i = notes (lastRows [] (journal.take i)))
    {cut : Nat} (bounded : cut < journal.length) {actor : Id} {birth : Nat}
    (request : journal[cut].request = .retire actor birth ∨ journal[cut].request = .remove actor birth) :
    ∃ address component, Repairs.GuardedBirthAddresses.Addressed trace birth address ∧
      Repairs.GuardedBirthAddresses.targetAt trace cut actor = some (address, component) := by
  let rows := lastRows [] (journal.take cut)
  have accepted := events cut bounded
  change check rows (cut + 1) journal[cut] = some (trace.event cut) at accepted
  cases applied : execute rows (cut + 1) journal[cut].request with
  | none => simp [check, applied] at accepted
  | some pair =>
    obtain ⟨event, after⟩ := pair
    have label : event = trace.event cut := by
      simp only [check, applied, Option.bind_eq_bind, Option.bind_some] at accepted
      split at accepted
      · exact Option.some.inj accepted
      · contradiction
    have target : (trace.event cut = .command (.retire actor) ∨
        trace.event cut = .command (.remove actor)) ∧ live rows actor = some birth := by
      rcases request with retireRequest | removeRequest
      · rw [retireRequest] at applied
        cases found : rows.get actor with
        | none => simp [execute, found] at applied
        | some row =>
          by_cases equal : row.birth = birth
          · have step : .command (.retire actor) = event := by
              simp [execute, found, equal] at applied
              exact applied.1
            exact ⟨.inl (label.symm.trans step.symm), by simp [live, found, equal]⟩
          · simp [execute, found, equal] at applied
      · rw [removeRequest] at applied
        cases found : rows.get actor with
        | none => simp [execute, found] at applied
        | some row =>
          by_cases ready : row.birth = birth ∧ removable rows actor row
          · have step : .command (.remove actor) = event := by
              simp [execute, found, ready] at applied
              exact applied.1
            exact ⟨.inr (label.symm.trans step.symm), by simp [live, found, ready.1]⟩
          · simp [execute, found, ready] at applied
    obtain ⟨address, component, found⟩ := Repairs.GuardedBirthAddresses.targetAt_command trace bounded target.1
    obtain ⟨actual, _, tagged, addressed, _, _⟩ :=
      (Repairs.GuardedBirthAddresses.targetAt_eq_some trace).mp found
    rw [cuts cut (Nat.le_of_lt bounded)] at tagged
    have same : actual = birth := Option.some.inj (tagged.symm.trans target.2)
    exact ⟨address, component, same ▸ addressed, found⟩

open Cordis.Repairs.GuardedBirthAddresses
  (Address Addressed occurrencesBefore isRootInsertion isParentStage)
open Cordis.Repairs.GuardedHistory (eventRule)
open Cordis.Repairs.Vestigial (eventActor)

private def journalRootAt (journal : List Proposal) (cut : Nat) : Bool :=
  match journalEventAt journal cut with
  | some (.command (.insert ..)) => true
  | _ => false

private def journalParentStage (journal : List Proposal) (parent : Nat) (cut : Nat) : Bool :=
  match journalEventAt journal cut with
  | none => false
  | some event => Repairs.EpisodeSelection.canBirth (eventRule event) &&
      (live (lastRows [] (journal.take cut)) (eventActor event) == some parent)

/-- Compute the recursive address of a live birth stamp from the journal. -/
def journalAddress (journal : List Proposal) (birth : Nat) : Option Address :=
  match birth with
  | 0 => none
  | cut + 1 => do
    let event ← journalEventAt journal cut
    match event with
    | .command (.insert ..) => some (.root (occurrencesBefore (journalRootAt journal) cut))
    | .command _ => none
    | .lifecycle .. => do
      let parent ← live (lastRows [] (journal.take cut)) (eventActor event)
      if parent < cut + 1 then
        (journalAddress journal parent).map fun address =>
          .child address (occurrencesBefore (journalParentStage journal parent) cut)
      else none
termination_by birth

theorem journal_address_of_addressed (journal : List Proposal) (trace : Trace program journal.length)
    (events : ∀ i (inside : i < journal.length),
      check (lastRows [] (journal.take i)) (i + 1) journal[i] = some (trace.event i))
    (cuts : ∀ i, i ≤ journal.length → trace.notes i = notes (lastRows [] (journal.take i)))
    {birth : Nat} {address : Address} (known : Addressed trace birth address) :
    journalAddress journal birth = some address := by
  have exactEvent (cut : Nat) (bounded : cut < journal.length) :
      journalEventAt journal cut = some (trace.event cut) := by
    simpa [journalEventAt, List.getElem?_eq_getElem bounded] using events cut bounded
  have count {first second : Nat → Bool} {cut : Nat}
      (same : ∀ i, i < cut → first i = second i) :
      occurrencesBefore first cut = occurrencesBefore second cut := by
    induction cut with
    | zero => rfl
    | succ i ih =>
      rw [occurrencesBefore, occurrencesBefore, same i (by omega), ih (fun j earlier => same j (by omega))]
  induction known with
  | @root cut name component bounded event =>
    have rank : occurrencesBefore (journalRootAt journal) cut = occurrencesBefore (isRootInsertion trace) cut :=
      count fun i earlier => by
        rw [journalRootAt, exactEvent i (by omega), isRootInsertion]
        cases trace.event i with
        | lifecycle => rfl
        | command cmd => cases cmd <;> rfl
    simp [journalAddress, exactEvent cut bounded, event, rank]
  | @child cut parentBirth name parent bounded canBirth vacant present parentTag _ ih =>
    have older := (Repairs.GuardedBirthMatching.recorded_birth trace (Nat.le_of_lt bounded) parentTag).2
    have rank : occurrencesBefore (journalParentStage journal parentBirth) cut =
        occurrencesBefore (isParentStage trace parentBirth) cut :=
      count fun i earlier => by
        have bounded : i < journal.length := by omega
        simp [journalParentStage, isParentStage, Trace.rule, Trace.actor, exactEvent i bounded,
          cuts i (Nat.le_of_lt bounded), notes]
    have liveParent : live (lastRows [] (journal.take cut)) (eventActor (trace.event cut)) = some parentBirth := by
      simpa only [Trace.actor, cuts cut (Nat.le_of_lt bounded), notes] using parentTag
    cases event : trace.event cut with
    | command cmd =>
      cases cmd <;> simp [Trace.rule, event, eventRule, Repairs.ExchangeReplay.commandRule, Repairs.EpisodeSelection.canBirth] at canBirth
    | lifecycle kind actor =>
      rw [event] at liveParent
      simp [journalAddress, exactEvent cut bounded, event, liveParent, ih, rank, show parentBirth < cut + 1 by omega]

open Cordis.Repairs.GuardedBirthAddresses (AddressedCommand commandAt targetAt targetAt_eq_some targetAt_command)

inductive JournalCommand where
  | insert (name : Id) (declaration : Declaration)
  | retire (target : Address) (declaration : Declaration)
  | remove (target : Address) (declaration : Declaration)

def JournalCommand.spec : JournalCommand → AddressedCommand Id Id Code
  | .insert name declaration => .insert name declaration.spec
  | .retire target declaration => .retire target declaration.spec
  | .remove target declaration => .remove target declaration.spec

/-- Read the finite declaration as well as the checked command target. -/
def journalCommandAt (journal : List Proposal) (cut : Nat) : Option JournalCommand := do
  let event ← journalEventAt journal cut
  let target (name : Id) := do
    let row ← (lastRows [] (journal.take cut)).get name
    let address ← journalAddress journal row.birth
    pure (address, row.declaration)
  match event with
  | .command (.insert name _) => do
    let row ← (lastRows [] (journal.take (cut + 1))).get name
    pure (.insert name row.declaration)
  | .command (.retire name) => (target name).map fun (address, declaration) => .retire address declaration
  | .command (.remove name) => (target name).map fun (address, declaration) => .remove address declaration
  | .lifecycle .. => none

def journalCommands (journal : List Proposal) : List JournalCommand :=
  (List.range journal.length).filterMap (journalCommandAt journal)

def journalInput (journal : List Proposal) : List (AddressedCommand Id Id Code) :=
  (journalCommands journal).map JournalCommand.spec

theorem journal_input_matches_trace (journal : List Proposal) (trace : Trace program journal.length)
    (events : ∀ i (inside : i < journal.length),
      check (lastRows [] (journal.take i)) (i + 1) journal[i] = some (trace.event i))
    (cuts : ∀ i, i ≤ journal.length →
      trace.state i = registry (lastRows [] (journal.take i)) ∧ trace.notes i = notes (lastRows [] (journal.take i))) :
    journalInput journal = orchestrationInput trace := by
  have exactAt (cut : Nat) (bounded : cut < journal.length) : (journalCommandAt journal cut).map JournalCommand.spec = commandAt trace cut := by
    have exactEvent : journalEventAt journal cut = some (trace.event cut) := by
      simpa [journalEventAt, List.getElem?_eq_getElem bounded] using events cut bounded
    have readTarget {name : Id} {address : Address} {component : Calculus.Component Id Code}
        (known : targetAt trace cut name = some (address, component)) :
        ∃ row, (lastRows [] (journal.take cut)).get name = some row ∧
          journalAddress journal row.birth = some address ∧ row.declaration.spec = component := by
      obtain ⟨birth, fiber, tag, addressed, found, payload⟩ := (targetAt_eq_some trace).mp known
      rw [(cuts cut (Nat.le_of_lt bounded)).1] at found
      obtain ⟨row, rowFound, rfl⟩ := Option.map_eq_some_iff.mp found
      rw [(cuts cut (Nat.le_of_lt bounded)).2] at tag
      have stamp : row.birth = birth := by simpa [notes, live, rowFound] using tag
      exact ⟨row, rowFound, stamp.symm ▸ journal_address_of_addressed journal trace events
        (fun i hi => (cuts i hi).2) addressed, payload⟩
    cases event : trace.event cut with
    | lifecycle => simp [journalCommandAt, commandAt, exactEvent, event]
    | command cmd =>
      cases cmd with
      | insert name component =>
        have step := (trace.step cut bounded).1
        rw [event] at step
        have found : registry (lastRows [] (journal.take (cut + 1))) name =
            some (Calculus.fresh component none) := by
          rw [← (cuts (cut + 1) (by omega)).1, step.2, OrchestrationSorting.Command.apply, Calculus.put_self]
        obtain ⟨row, rowFound, represented⟩ := Option.map_eq_some_iff.mp found
        have payload : row.declaration.spec = component := congrArg Calculus.Fiber.component represented
        simp [journalCommandAt, commandAt, exactEvent, event, rowFound, JournalCommand.spec, payload]
      | retire name =>
        obtain ⟨address, component, target⟩ := targetAt_command trace bounded (.inl event)
        obtain ⟨row, found, addressed, payload⟩ := readTarget target
        simp [journalCommandAt, commandAt, exactEvent, event, target, found, addressed, JournalCommand.spec, payload]
      | remove name =>
        obtain ⟨address, component, target⟩ := targetAt_command trace bounded (.inr event)
        obtain ⟨row, found, addressed, payload⟩ := readTarget target
        simp [journalCommandAt, commandAt, exactEvent, event, target, found, addressed, JournalCommand.spec, payload]
  unfold journalInput journalCommands orchestrationInput
  rw [List.map_filterMap]
  change (List.range journal.length).filterMap (id ∘ (fun cut => (journalCommandAt journal cut).map JournalCommand.spec)) =
    (List.range journal.length).filterMap (id ∘ commandAt trace)
  rw [← List.filterMap_map, ← List.filterMap_map]
  congr 1
  exact List.map_congr_left fun cut member => exactAt cut (List.mem_range.mp member)

private def sameKeys (left right : List Id) : Bool :=
  left.all right.contains && right.all left.contains

private theorem sameKeys_iff (left right : List Id) :
    sameKeys left right = true ↔ (fun key => left.contains key) = (fun key => right.contains key) := by
  simp only [sameKeys, Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem]
  constructor
  · rintro ⟨forward, backward⟩
    funext key
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun yes => forward key (of_decide_eq_true yes),
      fun yes => backward key (of_decide_eq_true yes)⟩
  · intro same
    refine ⟨?_, ?_⟩
    · intro key member
      exact (congrFun same key).symm.trans (decide_eq_true member)
    · intro key member
      exact (congrFun same key).trans (decide_eq_true member)

/-- Compare declarations as components. Required and provided keys are
sets, so list order and duplicate keys do not affect the result. -/
def Declaration.sameComponent (left right : Declaration) : Bool :=
  sameKeys left.requires right.requires && sameKeys left.provides right.provides &&
    decide (left.entry = right.entry)

theorem Declaration.sameComponent_iff (left right : Declaration) :
    left.sameComponent right = true ↔ left.spec = right.spec := by
  simp only [Declaration.sameComponent, Bool.and_eq_true, decide_eq_true_eq, sameKeys_iff,
    Declaration.spec, Calculus.Component.mk.injEq]
  exact and_assoc

def JournalCommand.same (left right : JournalCommand) : Bool :=
  match left, right with
  | .insert a first, .insert b second => decide (a = b) && first.sameComponent second
  | .retire a first, .retire b second | .remove a first, .remove b second =>
    decide (a = b) && first.sameComponent second
  | _, _ => false

theorem JournalCommand.same_iff (left right : JournalCommand) :
    left.same right = true ↔ left.spec = right.spec := by
  cases left <;> cases right <;>
    simp [JournalCommand.same, JournalCommand.spec, Declaration.sameComponent_iff]

private def sameCommands : List JournalCommand → List JournalCommand → Bool
  | [], [] => true
  | a :: rest, b :: remaining => a.same b && sameCommands rest remaining
  | _, _ => false

private theorem sameCommands_iff (left right : List JournalCommand) :
    sameCommands left right = true ↔ left.map JournalCommand.spec = right.map JournalCommand.spec := by
  induction left generalizing right with
  | nil => cases right <;> simp [sameCommands]
  | cons a rest ih => cases right <;> simp [sameCommands, JournalCommand.same_iff, ih]

/-- Compare the entire addressed command sequence of two journals. -/
def sameJournalInput (left right : List Proposal) : Bool :=
  sameCommands (journalCommands left) (journalCommands right)

theorem sameJournalInput_iff (left right : List Proposal) :
    sameJournalInput left right = true ↔ journalInput left = journalInput right :=
  sameCommands_iff (journalCommands left) (journalCommands right)

/-- The exact addressed input is independent of the guarded trace
witness used for an accepted journal. -/
theorem journal_addressed_input_unique (journal : List Proposal)
    (first second : Trace program journal.length)
    (firstEvents : ∀ i (inside : i < journal.length),
      check (lastRows [] (journal.take i)) (i + 1) journal[i] = some (first.event i))
    (secondEvents : ∀ i (inside : i < journal.length),
      check (lastRows [] (journal.take i)) (i + 1) journal[i] = some (second.event i))
    (firstCuts : ∀ i, i ≤ journal.length →
      first.state i = registry (lastRows [] (journal.take i)) ∧ first.notes i = notes (lastRows [] (journal.take i)))
    (secondCuts : ∀ i, i ≤ journal.length →
      second.state i = registry (lastRows [] (journal.take i)) ∧ second.notes i = notes (lastRows [] (journal.take i))) :
    orchestrationInput first = orchestrationInput second := by
  apply Repairs.GuardedBirthAddresses.orchestrationInput_of_representation first second
  · intro i bounded
    exact Option.some.inj ((firstEvents i bounded).symm.trans (secondEvents i bounded))
  · intro i bounded
    exact congrArg Prod.fst ((firstCuts i bounded).2.trans (secondCuts i bounded).2.symm)
  · intro i bounded name
    rw [(firstCuts i bounded).1, (secondCuts i bounded).1]

theorem endpoint_bindings {left right : Rows}
    (agrees : EndpointAgreement literalEquality (registry left) (registry right)) :
    ∃ names : Renaming.Permutation Id, ∀ owner key,
      binding left owner key = binding right (names.toFun owner) key := by
  obtain ⟨names, bindings⟩ := agrees.tables literalEquality
  have packed (rows : Rows) (owner key : Id) :
      StageRecovery.tableAt (registry rows) owner key = (binding rows owner key).map (pack key) := by
    cases found : rows.get owner <;> simp [StageRecovery.tableAt, registry, binding, found, Row.spec]
  refine ⟨names, fun owner key => ?_⟩
  have related := bindings owner key
  rw [packed, packed] at related
  cases a : binding left owner key <;>
    cases b : binding right (names.toFun owner) key <;>
    simp only [a, b, Option.map_none, Option.map_some, OptionRel] at related ⊢
  exact congrArg some (TypedCoeffectReplay.packed_related literalEquality key _ _ |>.mp related)

/-- An accepted trace with no unload in the journal has no closed episode. -/
theorem journal_open_of_no_unload (journal : List Proposal) (trace : Trace program journal.length)
    (events : ∀ i (inside : i < journal.length),
      check (lastRows [] (journal.take i)) (i + 1) journal[i] = some (trace.event i))
    (noUnload : ∀ proposal ∈ journal, proposal.rule ≠ .unload) :
    ¬ Nonempty (Repairs.GuardedHistory.ClosedEpisode trace) := by
  rintro ⟨episode⟩
  have bounded := episode.interval.bounded
  have unload := (Repairs.GuardedHistory.unload_boundary trace episode.interval).1
  have label := (check_sound _ _ _ _ (events episode.closed bounded)).1
  rw [unload] at label
  exact noUnload journal[episode.closed] (List.getElem_mem bounded) label.symm

/-- The journal rule scan decides whether the reconstructed guarded trace
has any closed episode. -/
def noUnloads (journal : List Proposal) : Bool :=
  journal.all fun proposal => decide (proposal.rule ≠ .unload)

theorem journal_open_iff_no_unloads (journal : List Proposal) (trace : Trace program journal.length)
    (events : ∀ i (inside : i < journal.length),
      check (lastRows [] (journal.take i)) (i + 1) journal[i] = some (trace.event i)) :
    (¬ Nonempty (Repairs.GuardedHistory.ClosedEpisode trace)) ↔ noUnloads journal = true := by
  simp only [noUnloads, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro opened proposal member
    obtain ⟨index, bounded, rfl⟩ := List.mem_iff_getElem.mp member
    have label := (check_sound _ _ _ _ (events index bounded)).1
    exact label ▸ trace.rule_ne_unload opened bounded
  · exact journal_open_of_no_unload journal trace events

/-- Check that every declared provision of an active row has a binding.
Ownership for accepted journals supplies the converse. -/
def totalProvisions (rows : Rows) : Bool :=
  allRows rows fun _ row =>
    if row.status.isActive then
      row.declaration.provides.all fun key => (row.table.get key).isSome
    else true

theorem totalProvisions_sound {rows : Rows} (owned : Safety.Owned (registry rows))
    (checked : totalProvisions rows = true) :
    SupportAtQuiescence.TotalProvision (registry rows) := by
  intro name fiber present available key
  obtain ⟨row, found, rfl⟩ := Option.map_eq_some_iff.mp present
  have active : row.status.isActive = true := by
    cases phase : row.status <;> simp_all [Row.spec, Status.spec, Status.isActive, Calculus.Phase.available]
  have complete := (allRows_iff ..).mp checked name row found
  simp only [active, if_true, List.all_eq_true] at complete
  constructor
  · exact owned name (row.spec name) key present
  · intro declared missing
    have member : key ∈ row.declaration.provides := List.contains_iff_mem.mp declared
    have existsAt := complete key member
    cases value : row.table.get key <;> simp_all [Row.spec]

/-- Provision totality can be certified even after guarded unload and reuse. -/
theorem certified_total_provisions (journal : List Proposal)
    (accepted : validate [] 0 journal = true) (published : totalProvisions (lastRows [] journal) = true) :
    SupportAtQuiescence.TotalProvision (registry (lastRows [] journal)) := by
  obtain ⟨trace, endpoint, _, _, _⟩ := validated_trace journal accepted
  have owned := (trace.ownership journal.length (Nat.le_refl _)).1
  rw [endpoint] at owned
  exact totalProvisions_sound owned published

private def uninstalledDependency (rows : Rows) (provider consumer : Id) : Bool :=
  match rows.get provider, rows.get consumer with
  | some supply, some demand =>
    supply.status.view.isNone && demand.status.view.isNone && !demand.retired &&
      demand.declaration.requires.any (fun key => supply.declaration.provides.contains key)
  | _, _ => false

private theorem uninstalledDependency_iff (rows : Rows) (provider consumer : Id) :
    uninstalledDependency rows provider consumer = true ↔
      Results.UninstalledSupportDependencies (registry rows) provider consumer := by
  have installed (name : Id) :
      Results.SupportInstalled (registry rows) name ↔
        ((rows.get name).bind (fun row => row.status.view)).isSome = true := by
    cases present : rows.get name with
    | none => simp [Results.SupportInstalled, registry, present]
    | some row =>
      cases status : row.status <;>
        simp [Results.SupportInstalled, registry, present, Row.spec, Status.spec, status,
          Status.view, Calculus.Phase.committed]
  cases supply : rows.get provider with
  | none => simp [uninstalledDependency, Results.UninstalledSupportDependencies, Progress.Depends, registry, supply]
  | some supplying =>
    cases demand : rows.get consumer with
    | none => simp [uninstalledDependency, Results.UninstalledSupportDependencies, Progress.Depends, registry, demand]
    | some consuming =>
      have rawSupply : registry rows provider = some (supplying.spec provider) := by simp [registry, supply]
      have rawDemand : registry rows consumer = some (consuming.spec consumer) := by simp [registry, demand]
      have noSupply : supplying.status.view.isNone = true ↔ ¬ Results.SupportInstalled (registry rows) provider := by
        rw [installed, supply]
        cases status : supplying.status.view <;> simp [status]
      have noDemand : consuming.status.view.isNone = true ↔ ¬ Results.SupportInstalled (registry rows) consumer := by
        rw [installed, demand]
        cases status : consuming.status.view <;> simp [status]
      simp only [uninstalledDependency, supply, demand, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_true, noSupply, noDemand, Results.UninstalledSupportDependencies]
      constructor
      · rintro ⟨⟨⟨ns, nd⟩, live⟩, key, required, provides⟩
        exact ⟨⟨_, _, key, rawDemand, rawSupply, List.contains_iff_mem.mpr required, provides⟩,
          ⟨_, rawDemand, live⟩, ns, nd⟩
      · rintro ⟨⟨c, p, key, cAt, pAt, required, provides⟩, ⟨liveRow, liveAt, live⟩, ns, nd⟩
        cases Option.some.inj (cAt.symm.trans rawDemand)
        cases Option.some.inj (pAt.symm.trans rawSupply)
        cases Option.some.inj (liveAt.symm.trans rawDemand)
        exact ⟨⟨⟨ns, nd⟩, live⟩, key, List.contains_iff_mem.mp required, provides⟩

private def peelDependencies (edge : Id → Id → Bool) : Nat → List Id → Bool
  | 0, names => names.isEmpty
  | fuel + 1, names =>
    if names.isEmpty then true else
      match names.find? (fun target => names.all fun prior => !edge prior target) with
      | none => false
      | some source => peelDependencies edge fuel (names.filter (· != source))

/-- Decide acyclicity of the restricted provider graph by removing vertices
with no incoming edge among the vertices still present. -/
def supportAcyclic (rows : Rows) : Bool :=
  peelDependencies (uninstalledDependency rows) rows.length (rows.map Prod.fst)

private def dependencyOn (edge : Id → Id → Bool) (names : List Id) (prior target : Id) : Prop :=
  edge prior target = true ∧ prior ∈ names ∧ target ∈ names

private theorem peelDependencies_sound (edge : Id → Id → Bool) (fuel : Nat) (names : List Id)
    (checked : peelDependencies edge fuel names = true) :
    FiniteOrder.Acyclic (dependencyOn edge names) := by
  induction fuel generalizing names with
  | zero =>
    obtain rfl := List.isEmpty_iff.mp checked
    intro name cycle
    cases cycle <;> simp_all [dependencyOn]
  | succ fuel ih =>
    cases empty : names.isEmpty with
    | true =>
      obtain rfl := List.isEmpty_iff.mp empty
      intro name cycle
      cases cycle <;> simp_all [dependencyOn]
    | false =>
      cases selected : names.find? (fun target => names.all fun prior => !edge prior target) with
      | none => simp [peelDependencies, empty, selected] at checked
      | some source =>
        have test : (names.all fun prior => !edge prior source) = true := List.find?_some (p := fun target => names.all fun prior => !edge prior target) selected
        have absent := List.all_eq_true.mp test
        have avoid {prior target : Id} (link : dependencyOn edge names prior target) : target ≠ source := by
          intro same
          subst target
          have missing := absent prior link.2.1
          simp [link.1] at missing
        intro name cycle
        have endAvoids {first last : Id} (path : FiniteOrder.Chain (dependencyOn edge names) first last) :
            last ≠ source := by
          cases path with
          | single link | tail _ link => exact avoid link
        have restrict {first last : Id} (path : FiniteOrder.Chain (dependencyOn edge names) first last)
            (safe : first ≠ source) :
            FiniteOrder.Chain (dependencyOn edge (names.filter (· != source))) first last := by
          have keep {a b : Id} (link : dependencyOn edge names a b) (aSafe : a ≠ source) :
              dependencyOn edge (names.filter (· != source)) a b :=
            ⟨link.1, List.mem_filter.mpr ⟨link.2.1, bne_iff_ne.mpr aSafe⟩,
              List.mem_filter.mpr ⟨link.2.2, bne_iff_ne.mpr (avoid link)⟩⟩
          induction path with
          | single link => exact .single (keep link safe)
          | tail previous link lifted => exact .tail lifted (keep link (endAvoids previous))
        exact ih _ (by simpa [peelDependencies, empty, selected] using checked) name
          (restrict cycle (endAvoids cycle))

private theorem peelDependencies_complete (edge : Id → Id → Bool) (fuel : Nat) (names : List Id)
    (enough : names.length ≤ fuel) (acyclic : FiniteOrder.Acyclic (dependencyOn edge names)) :
    peelDependencies edge fuel names = true := by
  classical
  induction fuel generalizing names with
  | zero =>
    have empty : names = [] := List.length_eq_zero_iff.mp (by omega)
    subst names
    rfl
  | succ fuel ih =>
    cases names with
    | nil => rfl
    | cons head rest =>
      let names := head :: rest
      have order := FiniteOrder.wellFounded_of_finite_acyclic (dependencyOn edge names) names
        (fun _ _ link => link.2.1) acyclic
      have sourceExists (name : Id) (member : name ∈ names) :
          ∃ source ∈ names, (names.all fun prior => !edge prior source) = true := by
        revert member
        apply order.induction name
        intro target next member
        by_cases incoming : ∃ prior ∈ names, edge prior target = true
        · obtain ⟨prior, inside, link⟩ := incoming
          exact next prior ⟨link, inside, member⟩ inside
        · refine ⟨target, member, List.all_eq_true.mpr ?_⟩
          intro prior inside
          cases link : edge prior target
          · rfl
          · exact False.elim (incoming ⟨prior, inside, link⟩)
      obtain ⟨candidate, inside, test⟩ := sourceExists head (by simp [names])
      have found : (names.find? fun target => names.all fun prior => !edge prior target).isSome = true :=
        List.find?_isSome.mpr ⟨candidate, inside, test⟩
      cases selected : names.find? (fun target => names.all fun prior => !edge prior target) with
      | none => simp [selected] at found
      | some source =>
        have member := List.mem_of_find?_eq_some selected
        have shorter : (names.filter (· != source)).length < names.length := by
          apply List.length_filter_lt_length_iff_exists.mpr
          exact ⟨source, member, by simp⟩
        have restricted : FiniteOrder.Acyclic (dependencyOn edge (names.filter (· != source))) := by
          have lift {first last : Id}
              (path : FiniteOrder.Chain (dependencyOn edge (names.filter (· != source))) first last) :
              FiniteOrder.Chain (dependencyOn edge names) first last := by
            have widen {a b : Id} (link : dependencyOn edge (names.filter (· != source)) a b) :
                dependencyOn edge names a b :=
              ⟨link.1, (List.mem_filter.mp link.2.1).1, (List.mem_filter.mp link.2.2).1⟩
            induction path with
            | single link => exact .single (widen link)
            | tail _ link before => exact .tail before (widen link)
          exact fun name cycle => acyclic name (lift cycle)
        change peelDependencies edge (fuel + 1) names = true
        have nonempty : names.isEmpty = false := rfl
        simp only [peelDependencies, nonempty, Bool.false_eq_true, if_false, selected]
        change names.length ≤ fuel + 1 at enough
        exact ih _ (by omega) restricted

theorem supportAcyclic_iff (rows : Rows) :
    supportAcyclic rows = true ↔
      FiniteOrder.Acyclic (Results.UninstalledSupportDependencies (registry rows)) := by
  have recorded {name : Id} {row : F} (present : registry rows name = some row) :
      name ∈ rows.map Prod.fst := by
    obtain ⟨entry, found, _⟩ := Option.map_eq_some_iff.mp present
    have existsAt : (rows.lookup name).isSome = true := by
      change (rows.get name).isSome = true
      simp [found]
    obtain ⟨pair, inside, equal⟩ := List.lookup_isSome_iff.mp existsAt
    exact List.mem_map.mpr ⟨pair, inside, (beq_iff_eq.mp equal).symm⟩
  have relation : dependencyOn (uninstalledDependency rows) (rows.map Prod.fst) =
      Results.UninstalledSupportDependencies (registry rows) := by
    funext prior target
    apply propext
    constructor
    · exact fun edge => (uninstalledDependency_iff rows prior target).mp edge.1
    · intro edge
      obtain ⟨_, _, _, targetAt, priorAt, _, _⟩ := edge.1
      exact ⟨(uninstalledDependency_iff rows prior target).mpr edge, recorded priorAt, recorded targetAt⟩
  rw [← relation]
  exact ⟨peelDependencies_sound _ _ _, peelDependencies_complete _ _ _ (by simp)⟩

/-- Lemmas 75 and 77 at the actual final registry of an accepted quiet
journal, including journals with guarded unload and name reuse. -/
theorem certified_support (journal : List Proposal) (accepted : validate [] 0 journal = true)
    (settled : quiet (lastRows [] journal) = true)
    (published : totalProvisions (lastRows [] journal) = true)
    (acyclic : FiniteOrder.Acyclic (Results.UninstalledSupportDependencies (registry (lastRows [] journal)))) :
    WellFounded (Results.SupportConsults (registry (lastRows [] journal))) ∧
      SupportAtQuiescence.Solution (registry (lastRows [] journal))
        (SupportAtQuiescence.Active (registry (lastRows [] journal))) ∧
      ∀ set, SupportAtQuiescence.Solution (registry (lastRows [] journal)) set →
        set = SupportAtQuiescence.Active (registry (lastRows [] journal)) := by
  obtain ⟨trace, endpoint, _, _, _⟩ := validated_trace journal accepted
  have dependencies : FiniteOrder.Acyclic (Results.UninstalledSupportDependencies (trace.state journal.length)) :=
    endpoint.symm ▸ acyclic
  have quietCut : Progress.Quiet (trace.state journal.length) := endpoint.symm ▸ quiet_sound _ settled
  have owned := (trace.ownership journal.length (Nat.le_refl _)).1
  rw [endpoint] at owned
  have total : SupportAtQuiescence.TotalProvision (trace.state journal.length) :=
    endpoint.symm ▸ totalProvisions_sound owned published
  simpa only [endpoint] using Repairs.SupportLinearization.guarded_support_active trace dependencies quietCut total

/-- The support check leaves scheduling untouched and tests only the
premises needed at this cut. -/
def supportReady (rows : Rows) : Bool :=
  quiet rows && totalProvisions rows && supportAcyclic rows

theorem certified_support_check (journal : List Proposal) (accepted : validate [] 0 journal = true)
    (checked : supportReady (lastRows [] journal) = true) :
    WellFounded (Results.SupportConsults (registry (lastRows [] journal))) ∧
      SupportAtQuiescence.Solution (registry (lastRows [] journal))
        (SupportAtQuiescence.Active (registry (lastRows [] journal))) ∧
      ∀ set, SupportAtQuiescence.Solution (registry (lastRows [] journal)) set →
        set = SupportAtQuiescence.Active (registry (lastRows [] journal)) := by
  obtain ⟨⟨settled, published⟩, acyclic⟩ := by simpa only [supportReady, Bool.and_eq_true] using checked
  exact certified_support journal accepted settled published ((supportAcyclic_iff _).mp acyclic)

theorem certified_open_support (journal : List Proposal) (accepted : validate [] 0 journal = true)
    (_opened : noUnloads journal = true) (settled : quiet (lastRows [] journal) = true)
    (published : totalProvisions (lastRows [] journal) = true)
    (acyclic : FiniteOrder.Acyclic (Results.UninstalledSupportDependencies (registry (lastRows [] journal)))) :
    WellFounded (Results.SupportConsults (registry (lastRows [] journal))) ∧
      SupportAtQuiescence.Solution (registry (lastRows [] journal))
        (SupportAtQuiescence.Active (registry (lastRows [] journal))) ∧
      ∀ set, SupportAtQuiescence.Solution (registry (lastRows [] journal)) set →
        set = SupportAtQuiescence.Active (registry (lastRows [] journal)) :=
  certified_support journal accepted settled published acyclic

/-- Equal surviving addressed commands give equal final runtime bindings,
up to a permutation of names, for two accepted quiet journals. -/
theorem certified_confluence (left right : List Proposal)
    (leftAccepted : validate [] 0 left = true) (rightAccepted : validate [] 0 right = true)
    (leftQuiet : quiet (lastRows [] left) = true) (rightQuiet : quiet (lastRows [] right) = true)
    (same : ∀ (first : Trace program left.length) (second : Trace program right.length),
      (∀ i (inside : i < left.length),
        check (lastRows [] (left.take i)) (i + 1) left[i] = some (first.event i)) →
      (∀ i (inside : i < right.length),
        check (lastRows [] (right.take i)) (i + 1) right[i] = some (second.event i)) →
      (∀ i, i ≤ left.length →
        first.state i = registry (lastRows [] (left.take i)) ∧ first.notes i = notes (lastRows [] (left.take i))) →
      (∀ i, i ≤ right.length →
        second.state i = registry (lastRows [] (right.take i)) ∧ second.notes i = notes (lastRows [] (right.take i))) →
      ∀ {firstLength secondLength : Nat}
        (firstReduced : Trace program firstLength) (secondReduced : Trace program secondLength)
        (firstMap secondMap : Nat → Nat),
        RetainedEvents first firstReduced firstMap → RetainedEvents second secondReduced secondMap →
        (¬ Nonempty (Repairs.GuardedHistory.ClosedEpisode firstReduced)) →
        (¬ Nonempty (Repairs.GuardedHistory.ClosedEpisode secondReduced)) →
        Progress.Quiet (firstReduced.state firstLength) → Progress.Quiet (secondReduced.state secondLength) →
        orchestrationInput firstReduced = orchestrationInput secondReduced) :
    ∃ names : Renaming.Permutation Id, ∀ owner key,
      binding (lastRows [] left) owner key = binding (lastRows [] right) (names.toFun owner) key := by
  letI : Setoid Scalar := TypedCoeffectReplay.setoid literalEquality
  obtain ⟨first, firstEnd, _, firstEvents, firstCuts⟩ := validated_trace left leftAccepted
  obtain ⟨second, secondEnd, _, secondEvents, secondCuts⟩ := validated_trace right rightAccepted
  obtain ⟨_, firstReduced, firstMap, _, firstOpen, firstKept, _, _, firstQuiet, _, _, firstErased, firstRelated⟩ :=
    Repairs.GuardedHistory.eliminate_closed_episodes first (firstEnd ▸ quiet_sound _ leftQuiet)
      literalEquality recovery commute respect
  obtain ⟨_, secondReduced, secondMap, _, secondOpen, secondKept, _, _, secondQuiet, _, _, secondErased, secondRelated⟩ :=
    Repairs.GuardedHistory.eliminate_closed_episodes second (secondEnd ▸ quiet_sound _ rightQuiet)
      literalEquality recovery commute respect
  have commands := same first second firstEvents secondEvents firstCuts secondCuts firstReduced secondReduced firstMap secondMap
    firstKept secondKept firstOpen secondOpen firstQuiet secondQuiet
  have agrees := (Repairs.GuardedConfluence.compare_surviving_endpoints literalEquality firstReduced secondReduced
    firstErased secondErased firstRelated secondRelated draw_insensitive firstOpen secondOpen firstQuiet secondQuiet
    commands recovery commute respect).1
  rw [firstEnd, secondEnd] at agrees
  exact endpoint_bindings agrees

/-- Decide whether every explicit journal command targets a root. -/
def rootOnlyJournalInput (journal : List Proposal) : Bool :=
  (journalCommands journal).all fun command =>
    match command with
    | .retire (.child _ _) _ | .remove (.child _ _) _ => false
    | _ => true

theorem rootOnlyJournalInput_sound (journal : List Proposal) (checked : rootOnlyJournalInput journal = true) :
    Repairs.GuardedCanonicalSchedule.RootOnlyInput (journalInput journal) := by
  intro parent stage component
  constructor <;> intro member <;>
    obtain ⟨command, inside, same⟩ := List.mem_map.mp member <;>
    have allowed := List.all_eq_true.mp checked command inside <;>
    cases command with
    | insert => cases same
    | retire path part | remove path part =>
      cases path <;> simp_all [JournalCommand.spec]

private inductive RootCommand where
  | insert (name : Id) (declaration : Declaration)
  | retire (name : Id)
  | remove (name : Id)

private def RootCommand.spec : RootCommand → OrchestrationSorting.Command Id Id Code
  | .insert name declaration => .insert name declaration.spec
  | .retire name => .retire name
  | .remove name => .remove name

private def RootCommand.same : RootCommand → RootCommand → Bool
  | .insert name declaration, .insert other payload =>
    decide (name = other) && declaration.sameComponent payload
  | .retire name, .retire other | .remove name, .remove other => decide (name = other)
  | _, _ => false

private theorem RootCommand.same_iff (first second : RootCommand) :
    first.same second = true ↔ first.spec = second.spec := by
  cases first <;> cases second <;> simp [RootCommand.same, RootCommand.spec, Declaration.sameComponent_iff]

private def rootInsertionName : JournalCommand → Option Id
  | .insert name _ => some name
  | _ => none

private def decodeJournalRoot (insertions : List Id) : JournalCommand → Option RootCommand
  | .insert name declaration => some (.insert name declaration)
  | .retire (.root ordinal) _ => insertions[ordinal]?.map .retire
  | .remove (.root ordinal) _ => insertions[ordinal]?.map .remove
  | _ => none

private def journalRootWord (journal : List Proposal) : List RootCommand :=
  let commands := journalCommands journal
  commands.filterMap (decodeJournalRoot (commands.filterMap rootInsertionName))

private theorem journalRootWord_spec (journal : List Proposal) (accepted : validate [] 0 journal = true) :
    (journalRootWord journal).map RootCommand.spec = journalRoots journal := by
  obtain ⟨trace, _, _, events, cuts⟩ := validated_trace journal accepted
  rw [journal_roots_match_trace journal trace events (fun i bounded => (cuts i bounded).1),
    Repairs.GuardedCanonicalSchedule.originalRoots_of_input, ← journal_input_matches_trace journal trace events cuts]
  unfold journalRootWord journalInput
  simp only [List.filterMap_map, List.map_filterMap]
  have names : List.filterMap rootInsertionName (journalCommands journal) =
      List.filterMap (Repairs.GuardedCanonicalSchedule.insertionName ∘ JournalCommand.spec) (journalCommands journal) := by
    have same (command : JournalCommand) :
        rootInsertionName command = Repairs.GuardedCanonicalSchedule.insertionName command.spec := by
      cases command <;> rfl
    rw [show rootInsertionName = _ from funext same]
    rfl
  rw [names]
  have same (insertions : List Id) (command : JournalCommand) :
      (decodeJournalRoot insertions command).map RootCommand.spec =
        Repairs.GuardedCanonicalSchedule.decodeRootCommand insertions command.spec := by
    cases command with
    | insert => rfl
    | retire path declaration | remove path declaration =>
      cases path with
      | child => rfl
      | root ordinal =>
        cases found : insertions[ordinal]? <;>
          simp [decodeJournalRoot, JournalCommand.spec, Repairs.GuardedCanonicalSchedule.decodeRootCommand, found,
            RootCommand.spec]
  congr 1
  funext command
  exact same _ _

/-- Compare the actual root-command words of two journals. Insertions
compare declarations as key sets, and retirements and removals compare
their literal target names. Stamps still govern journal validation. -/
def sameJournalRootWord (left right : List Proposal) : Bool :=
  (journalRootWord left).isEqv (journalRootWord right) RootCommand.same

theorem sameJournalRootWord_iff (left right : List Proposal)
    (leftAccepted : validate [] 0 left = true) (rightAccepted : validate [] 0 right = true) :
    sameJournalRootWord left right = true ↔ journalRoots left = journalRoots right := by
  rw [← journalRootWord_spec left leftAccepted, ← journalRootWord_spec right rightAccepted]
  unfold sameJournalRootWord
  generalize journalRootWord left = first
  generalize journalRootWord right = second
  induction first generalizing second with
  | nil => cases second <;> simp
  | cons head rest ih => cases second <;> simp [List.isEqv_cons₂, RootCommand.same_iff, ih]

/-- For root-only orchestration the root word determines the surviving
input after excision, including on journals that unload and reuse names. -/
theorem certified_confluence_of_root_only_journals (left right : List Proposal)
    (leftAccepted : validate [] 0 left = true) (rightAccepted : validate [] 0 right = true)
    (leftQuiet : quiet (lastRows [] left) = true) (rightQuiet : quiet (lastRows [] right) = true)
    (leftRoots : rootOnlyJournalInput left = true) (rightRoots : rootOnlyJournalInput right = true)
    (same : journalRoots left = journalRoots right) :
    EndpointAgreement literalEquality (registry (lastRows [] left)) (registry (lastRows [] right)) := by
  obtain ⟨first, firstEnd, _, firstEvents, firstCuts⟩ := validated_trace left leftAccepted
  obtain ⟨second, secondEnd, _, secondEvents, secondCuts⟩ := validated_trace right rightAccepted
  have sameRoots := (journal_roots_match_trace left first firstEvents (fun i bounded => (firstCuts i bounded).1)).symm.trans
    (same.trans (journal_roots_match_trace right second secondEvents (fun i bounded => (secondCuts i bounded).1)))
  have agrees := Repairs.GuardedCanonicalSchedule.confluence_of_root_only_input first second
    (firstEnd ▸ quiet_sound _ leftQuiet) (secondEnd ▸ quiet_sound _ rightQuiet)
    (journal_input_matches_trace left first firstEvents firstCuts ▸ rootOnlyJournalInput_sound left leftRoots)
    (journal_input_matches_trace right second secondEvents secondCuts ▸ rootOnlyJournalInput_sound right rightRoots)
    sameRoots draw_insensitive literalEquality recovery commute respect
  simpa only [firstEnd, secondEnd] using agrees

/-- An executable sufficient check for confluence of accepted root-only
journals, with no extra surviving-history witness from the caller. -/
def checkRootOnlyConfluence (left right : List Proposal) : Bool :=
  validate [] 0 left && validate [] 0 right &&
    quiet (lastRows [] left) && quiet (lastRows [] right) &&
    rootOnlyJournalInput left && rootOnlyJournalInput right && sameJournalRootWord left right

theorem checkRootOnlyConfluence_sound (left right : List Proposal)
    (checked : checkRootOnlyConfluence left right = true) :
    EndpointAgreement literalEquality (registry (lastRows [] left)) (registry (lastRows [] right)) := by
  obtain ⟨⟨⟨⟨⟨⟨leftValid, rightValid⟩, leftQuiet⟩, rightQuiet⟩, leftRoot⟩, rightRoot⟩, word⟩ :=
    by simpa only [checkRootOnlyConfluence, Bool.and_eq_true] using checked
  exact certified_confluence_of_root_only_journals left right leftValid rightValid leftQuiet rightQuiet
    leftRoot rightRoot ((sameJournalRootWord_iff left right leftValid rightValid).mp word)

/-- Without unloads, compare the original journal inputs directly. -/
theorem certified_open_endpoint_agreement (left right : List Proposal)
    (leftAccepted : validate [] 0 left = true) (rightAccepted : validate [] 0 right = true)
    (leftQuiet : quiet (lastRows [] left) = true) (rightQuiet : quiet (lastRows [] right) = true)
    (leftNoUnload : noUnloads left = true)
    (rightNoUnload : noUnloads right = true)
    (same : sameJournalInput left right = true) :
    EndpointAgreement literalEquality (registry (lastRows [] left)) (registry (lastRows [] right)) := by
  letI : Setoid Scalar := TypedCoeffectReplay.setoid literalEquality
  obtain ⟨first, firstEnd, _, firstEvents, firstCuts⟩ := validated_trace left leftAccepted
  obtain ⟨second, secondEnd, _, secondEvents, secondCuts⟩ := validated_trace right rightAccepted
  have lawful := TypedRegistry.encoded_program_callbacks ops literalEquality typedProgram recovery commute
  have agrees := (Repairs.GuardedConfluence.compare_surviving_endpoints literalEquality first second
    (.refl _) (.refl _) (first.self_related _ (Nat.le_refl _) lawful) (second.self_related _ (Nat.le_refl _) lawful)
    draw_insensitive ((journal_open_iff_no_unloads left first firstEvents).mpr leftNoUnload)
    ((journal_open_iff_no_unloads right second secondEvents).mpr rightNoUnload)
    (firstEnd ▸ quiet_sound _ leftQuiet) (secondEnd ▸ quiet_sound _ rightQuiet)
    ((journal_input_matches_trace left first firstEvents firstCuts).symm.trans
      (((sameJournalInput_iff left right).mp same).trans
        (journal_input_matches_trace right second secondEvents secondCuts))) recovery commute respect).1
  rw [firstEnd, secondEnd] at agrees
  exact agrees

theorem certified_confluence_without_unloads (left right : List Proposal)
    (leftAccepted : validate [] 0 left = true) (rightAccepted : validate [] 0 right = true)
    (leftQuiet : quiet (lastRows [] left) = true) (rightQuiet : quiet (lastRows [] right) = true)
    (leftNoUnload : noUnloads left = true)
    (rightNoUnload : noUnloads right = true)
    (same : sameJournalInput left right = true) :
    ∃ names : Renaming.Permutation Id, ∀ owner key,
      binding (lastRows [] left) owner key = binding (lastRows [] right) (names.toFun owner) key :=
  endpoint_bindings (certified_open_endpoint_agreement left right leftAccepted rightAccepted
    leftQuiet rightQuiet leftNoUnload rightNoUnload same)

private abbrev replayMeaning := TypedReplayContracts.coeffects ops literalEquality typedProgram recovery commute

private theorem inverse_succeeds (births : Id → Option Nat) (rows : Rows) (saved : Saved)
    (defined : Repairs.ReplayBindingDomains.InverseDefined replayMeaning (registry rows) saved.spec.token) :
    ∃ result, applyInverse births rows saved = some result := by
  obtain ⟨token, stamp⟩ := saved
  cases token with
  | unit | restrict | retire => exact ⟨_, rfl⟩
  | operate owner key delta =>
    obtain ⟨input, output, bound, restored⟩ := defined
    have packed : StageRecovery.tableAt (registry rows) owner key = (binding rows owner key).map (pack key) := by
      cases found : rows.get owner <;> simp [StageRecovery.tableAt, registry, binding, found, Row.spec]
    rw [packed] at bound
    obtain ⟨value, found, rfl⟩ := Option.map_eq_some_iff.mp bound
    change TypedCoeffectReplay.decodeInverse key (TypedCoeffectReplay.encodeMap key (shift (-delta)))
      (pack key value) = some output at restored
    rw [TypedCoeffectReplay.decode_encode, TypedCoeffectReplay.liftMap_pack] at restored
    obtain ⟨result, shifted, _⟩ := Option.map_eq_some_iff.mp restored
    exact ⟨write rows owner key (some result), by simp [applyInverse, found, shifted]⟩

private theorem discharge_succeeds (births : Id → Option Nat) (rows : Rows) (word : List Saved)
    (defined : Repairs.ReplayBindingDomains.WordDefined replayMeaning births (word.map Saved.spec) (registry rows)) :
    ∃ result, discharge births rows word = some result := by
  induction word generalizing rows with
  | nil => exact ⟨rows, rfl⟩
  | cons head rest ih =>
    have first := defined [] head.spec (rest.map Saved.spec) rfl
    obtain ⟨middle, applied⟩ := inverse_succeeds births rows head first
    have after := applyInverse_sound births rows head middle applied
    have remaining : Repairs.ReplayBindingDomains.WordDefined replayMeaning births
        (rest.map Saved.spec) (registry middle) := by
      intro prefixWord next suffixWord splitWord
      have step := defined (head.spec :: prefixWord) next suffixWord (by simp [splitWord])
      simpa only [Repairs.IncarnationReplay.replay, after] using step
    obtain ⟨result, replayed⟩ := ih middle remaining
    exact ⟨result, by simp [discharge, applied, replayed]⟩

/-- Every prefix of a saved word at an accepted journal cut can be replayed by the
actual runtime partial evaluator. Its reads and writes use the recorded
live birth stamps, and its registry agrees with guarded replay. -/
theorem accepted_journal_discharge_prefix (journal : List Proposal) (accepted : validate [] 0 journal = true)
    {cut : Nat} (bounded : cut ≤ journal.length) (actor : Id) (count : Nat) :
    let rows := lastRows [] (journal.take cut)
    ∃ result, discharge (live rows) rows ((savedAt rows actor).take count) = some result ∧
      registry result = Repairs.IncarnationReplay.replay (live rows)
        (((savedAt rows actor).take count).map Saved.spec) (registry rows) := by
  obtain ⟨trace, _, _, _, cuts⟩ := validated_trace journal accepted
  obtain ⟨stateEq, notesEq⟩ := cuts cut bounded
  have defined := Repairs.ReplayBindingDomains.saved_word_defined trace cut bounded replayMeaning actor
  rw [stateEq, notesEq] at defined
  have prefixDefined := defined.take replayMeaning count
  rw [notes, ← List.map_take] at prefixDefined
  obtain ⟨result, done⟩ := discharge_succeeds _ _ _ prefixDefined
  exact ⟨result, done, discharge_sound _ _ _ _ done⟩

/-- Every saved word at an accepted journal cut can be replayed by the
actual runtime partial evaluator. Its reads and writes use the recorded
live birth stamps, and its registry agrees with guarded replay. -/
theorem accepted_journal_discharge (journal : List Proposal) (accepted : validate [] 0 journal = true)
    {cut : Nat} (bounded : cut ≤ journal.length) (actor : Id) :
    let rows := lastRows [] (journal.take cut)
    ∃ result, discharge (live rows) rows (savedAt rows actor) = some result ∧
      registry result = Repairs.IncarnationReplay.replay (live rows)
        ((savedAt rows actor).map Saved.spec) (registry rows) := by
  let rows := lastRows [] (journal.take cut)
  simpa only [rows, List.take_length] using
    accepted_journal_discharge_prefix journal accepted bounded actor (savedAt rows actor).length

private theorem checked_cut (journal : List Proposal) (accepted : validate [] 0 journal = true)
    {cut : Nat} (bounded : cut < journal.length) {event : Event}
    (selected : journalEventAt journal cut = some event) :
    ∃ trace : Trace program journal.length, trace.event cut = event ∧ trace.rule cut = journal[cut].rule ∧
      trace.state cut = registry (lastRows [] (journal.take cut)) ∧ trace.notes cut = notes (lastRows [] (journal.take cut)) := by
  obtain ⟨trace, _, _, events, cuts⟩ := validated_trace journal accepted
  have checked := events cut bounded
  have actual : journalEventAt journal cut = some (trace.event cut) := by
    simpa [journalEventAt, List.getElem?_eq_getElem bounded] using checked
  exact ⟨trace, Option.some.inj (actual.symm.trans selected), (check_sound _ _ _ _ checked).1,
    cuts cut (Nat.le_of_lt bounded)⟩

/-- Clauses (1) and (3) select the identity map at a checked journal cut.
The same accepted application is used in both implications. -/
theorem journal_entangled_identity_cases (journal : List Proposal) (accepted : validate [] 0 journal = true)
    {cut : Nat} (bounded : cut < journal.length) {event : Event}
    (selected : journalEventAt journal cut = some event)
    (actor : Id) (row foreign : Row) (draw : Id)
    (present : (lastRows [] (journal.take cut)).get actor = some row)
    (foreignPresent : (lastRows [] (journal.take cut)).get (eventActor event) = some foreign)
    (different : eventActor event ≠ actor)
    {view : Calculus.View Id Id} (installed : (row.spec actor).phase.committed = some view) :
    let rows := lastRows [] (journal.take cut)
    let other := eventActor event
    let before := registry rows
    let recorded := notes rows
    let provider := EntangledApplications.ProviderOverlap (row.spec actor) (foreign.spec other)
    let consumer := EntangledApplications.ProviderOverlap (foreign.spec other) (row.spec actor)
    (provider ∨ consumer) →
    ∃ use middle,
      Repairs.GuardedPartialApplications.Application replayMeaning recorded other use before middle ∧
      use.allowed journal[cut].rule before other ∧
      let freeze := Repairs.FrozenGuardedApplications.freeze replayMeaning other draw use (recorded.2 other) recorded.1
      (provider → freeze = some) ∧
      ((∃ code word chosen, (row.spec actor).phase = .reloading code word chosen) → freeze = some) := by
  dsimp only
  intro entangled
  obtain ⟨trace, eventEq, label, stateEq, notesEq⟩ := checked_cut journal accepted bounded selected
  have actorEq : trace.actor cut = eventActor event := congrArg eventActor eventEq
  have localRow : trace.state cut actor = some (row.spec actor) := by simp [stateEq, registry, present]
  have otherRow : trace.state cut (trace.actor cut) = some (foreign.spec (eventActor event)) := by
    simp [stateEq, actorEq, registry, foreignPresent]
  have cases := Repairs.EntangledCleanupBoundary.guarded_identity_cases trace bounded localRow otherRow
    (Ne.symm (actorEq.symm ▸ different)) installed entangled
  obtain ⟨use, middle, _, applied, allowed, _, _, _, _, _⟩ :=
    Repairs.GuardedPartialApplications.trace_factorization trace replayMeaning bounded
  rw [stateEq, notesEq, eventEq] at applied
  change use.allowed (trace.rule cut) (trace.state cut) (trace.actor cut) at allowed
  rw [stateEq, actorEq, label] at allowed
  rw [label] at cases
  refine ⟨use, middle, applied, allowed, ?_, ?_⟩
  · intro provider
    exact Repairs.EntangledCleanupBoundary.freeze_identity_of_control replayMeaning allowed
      ((cases.1 provider).imp id Or.inl) _ _
  · intro loading
    exact Repairs.EntangledCleanupBoundary.freeze_identity_of_control replayMeaning allowed (cases.2 loading) _ _

/-- The guarded Lemma 67 table square at a checked journal cut uses the
actual accepted event and the birth stamps saved in the journal prefix. -/
theorem journal_entangled_table_square (journal : List Proposal) (accepted : validate [] 0 journal = true)
    {cut : Nat} (bounded : cut < journal.length) {event : Event}
    (selected : journalEventAt journal cut = some event)
    (actor : Id) (row foreign : Row)
    (present : (lastRows [] (journal.take cut)).get actor = some row)
    (foreignPresent : (lastRows [] (journal.take cut)).get (eventActor event) = some foreign)
    (different : eventActor event ≠ actor)
    (separate : ¬ EntangledApplications.ProviderOverlap (row.spec actor) (foreign.spec (eventActor event))) :
    let rows := lastRows [] (journal.take cut)
    let before := registry rows
    let recorded := notes rows
    let other := eventActor event
    let meaning := TypedReplayContracts.coeffects ops literalEquality typedProgram recovery commute
    let rollback := Repairs.IncarnationReplay.replay recorded.1 (recorded.2 actor)
    ∃ use middle nativeMiddle native,
      Repairs.GuardedPartialApplications.Application meaning recorded other use before middle ∧
      EntangledApplications.FrozenApplication program other use before nativeMiddle native ∧
      use.allowed journal[cut].rule before other ∧
      let revise := Repairs.EntangledCleanupBoundary.completedRevision use recorded.1 (recorded.2 other) native
      RuleEvaluation.TablesUnchanged (revise before) middle ∧
      ∀ owner key, OptionRel (meaning.observe key).r
        (StageRecovery.tableAt (rollback (revise before)) owner key)
        (StageRecovery.tableAt (revise (rollback before)) owner key) := by
  obtain ⟨trace, eventEq, label, stateEq, notesEq⟩ := checked_cut journal accepted bounded selected
  have actorEq : trace.actor cut = eventActor event := congrArg eventActor eventEq
  have localRow : trace.state cut actor = some (row.spec actor) := by simp [stateEq, registry, present]
  have otherRow : trace.state cut (trace.actor cut) = some (foreign.spec (eventActor event)) := by
    simp [stateEq, actorEq, registry, foreignPresent]
  have square := Repairs.EntangledCleanupBoundary.guarded_clause_two trace
    (TypedReplayContracts.coeffects ops literalEquality typedProgram recovery commute) bounded actor
    (row.spec actor) (foreign.spec (eventActor event)) localRow otherRow
    (actorEq.symm ▸ different) separate
  simpa only [stateEq, notesEq, actorEq, label] using square

end CordisRuntime

run_cmd Cordis.AxiomAudit.check `CordisRuntime
