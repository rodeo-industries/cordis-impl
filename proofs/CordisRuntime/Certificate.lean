import CordisRuntime.Step

/-! Acceptance is sound for the existing birth-stamped history relation. -/
namespace CordisRuntime

open Cordis
open Cordis.Repairs.GuardedSuffix (Transition)
open Cordis.Repairs.GuardedHistory (Trace eventRule)
open Cordis.Repairs.Vestigial (eventActor noteStep)
open Cordis.Repairs.IncarnationReplay (Capture)

private theorem advance_sound (rows : Rows) (stamp : Nat) (actor : Id) (row : Row)
    (found : rows.get actor = some row) (draw : Option Id) (abort : Bool) (event : Event) (out : Rows)
    (applied : advance rows stamp actor row draw abort = some (event, out)) :
    Transition program (notes rows) event (registry rows) (registry out) := by
  have present : registry rows actor = some (row.spec actor) := by simp [registry, found]
  cases phase : row.status with
  | inactive | active | unloading => simp [advance, phase] at applied
  | reloading code stack view =>
    have phased : (row.spec actor).phase = .reloading code (stack.map fun x => x.token.spec) (viewOf actor view) := by
      simp [Row.spec, phase, Status.spec]
    have guard := target_spec rows actor row view found
    cases abort with
    | true =>
      by_cases ready : target rows actor row view
      · simp [advance, phase, ready] at applied
      · simp [advance, phase, ready] at applied
        obtain ⟨rfl, rfl⟩ := applied
        rw [registry_mark]
        exact Labeled.Step.divert _ _ _ _ code _ _ [] present phased (ready ∘ guard.mpr) (.inl ⟨rfl, rfl⟩)
    | false =>
      cases landed : land rows stamp actor code draw with
      | none => simp [advance, phase, landed] at applied
      | some mid =>
        have valid := land_sound rows stamp actor code draw mid landed
        by_cases ready : target rows actor row view
        · cases next : mid.next with
          | none =>
            simp [advance, phase, landed, ready, next] at applied
            obtain ⟨rfl, rfl⟩ := applied
            rw [registry_mark]
            exact Labeled.Step.finish _ _ _ _ code _ _ _ present phased (guard.mp ready) (next ▸ valid)
          | some tail =>
            simp [advance, phase, landed, ready, next] at applied
            obtain ⟨rfl, rfl⟩ := applied
            rw [registry_mark]
            exact Labeled.Step.iter _ _ _ _ code _ _ _ tail present phased (guard.mp ready) (next ▸ valid)
        · simp [advance, phase, landed, ready] at applied
          obtain ⟨rfl, rfl⟩ := applied
          rw [registry_mark]
          exact Labeled.Step.divert _ _ _ _ code _ _ [mid.token.spec] present phased (ready ∘ guard.mpr)
            (.inr ⟨_, _, valid, rfl⟩)

theorem execute_sound (rows : Rows) (stamp : Nat) (request : Request) (event : Event) (out : Rows)
    (applied : execute rows stamp request = some (event, out)) :
    Transition program (notes rows) event (registry rows) (registry out) := by
  cases request with
  | insert actor decl =>
    by_cases ready : insertable rows actor decl none
    · simp [execute, ready] at applied
      obtain ⟨rfl, rfl⟩ := applied
      exact ⟨(insertable_spec ..).mp ready, registry_insert ..⟩
    · simp [execute, ready] at applied
  | retire actor birth =>
    cases found : rows.get actor with
    | none => simp [execute, found] at applied
    | some row =>
      by_cases same : row.birth = birth
      · simp [execute, found, same] at applied
        obtain ⟨rfl, rfl⟩ := applied
        exact ⟨show registry rows actor ≠ none by simp [registry, found], registry_retire ..⟩
      · simp [execute, found, same] at applied
  | remove actor birth =>
    cases found : rows.get actor with
    | none => simp [execute, found] at applied
    | some row =>
      by_cases same : row.birth = birth ∧ removable rows actor row
      · simp [execute, found, same] at applied
        obtain ⟨rfl, rfl⟩ := applied
        exact ⟨removable_sound rows actor row found same.2, registry_erase ..⟩
      · simp [execute, found, same] at applied
  | begin actor view =>
    cases found : rows.get actor with
    | none => simp [execute, found] at applied
    | some row =>
      by_cases ready : row.status = .inactive ∧ target rows actor row view
      · simp [execute, found, ready] at applied
        obtain ⟨rfl, rfl⟩ := applied
        rw [registry_mark]
        exact Labeled.Step.begin _ _ (row.spec actor) _ (by simp [registry, found])
          (by simp [Row.spec, ready.1, Status.spec]) (by simp [registry, found])
          ((target_spec rows actor row view found).mp ready.2)
      · simp [execute, found, ready] at applied
  | advance actor draw abort =>
    cases found : rows.get actor with
    | none => simp [execute, found] at applied
    | some row =>
      exact advance_sound rows stamp actor row found draw abort event out
        (by simpa [execute, found] using applied)
  | leave actor =>
    cases found : rows.get actor with
    | none => simp [execute, found] at applied
    | some row =>
      cases phase : row.status with
      | inactive | reloading | unloading => simp [execute, found, phase] at applied
      | active stack view =>
        by_cases ready : target rows actor row view
        · simp [execute, found, phase, ready] at applied
        · simp [execute, found, phase, ready] at applied
          obtain ⟨rfl, rfl⟩ := applied
          rw [registry_mark]
          exact Labeled.Step.leave _ _ (row.spec actor) _ _ (by simp [registry, found])
            (by simp [Row.spec, phase, Status.spec]) (ready ∘ (target_spec rows actor row view found).mpr)
  | unload actor =>
    cases found : rows.get actor with
    | none => simp [execute, found] at applied
    | some row =>
      cases phase : row.status with
      | inactive | reloading | active => simp [execute, found, phase] at applied
      | unloading stack view =>
        by_cases free : unrelied rows actor
        · cases ended : discharge (live rows) rows stack with
          | none => simp [execute, found, phase, free, ended] at applied
          | some mid =>
            simp [execute, found, phase, free, ended] at applied
            obtain ⟨rfl, rfl⟩ := applied
            refine ⟨row.spec actor, viewOf actor view, by simp [registry, found], ?_,
              unrelied_sound rows actor free, ?_⟩
            · simp [notes, savedAt, found, Row.spec, Status.spec, phase, Status.saved, Saved.spec, Function.comp_def]
            · rw [registry_mark, discharge_sound _ _ _ _ ended]
              simp [notes, savedAt, found, phase, Status.saved, Status.spec]
        · simp [execute, found, phase, free] at applied

private def expectedSaved (before after : Rows) (actor : Id) (stamp : Nat) (name : Id) : List Saved :=
  if name = actor then
    match savedAt after name with
    | [] => []
    | head :: tail =>
      if (savedAt before name).length < (head :: tail).length then ⟨head.token, stamp⟩ :: savedAt before name
      else savedAt before name
  else savedAt before name

private def noteAt (before after : Rows) (actor : Id) (stamp : Nat) (name : Id) : Bool :=
  decide (live after name = (after.get name).map (fun _ => (live before name).getD stamp)) &&
    decide (savedAt after name = expectedSaved before after actor stamp name)

def checkNotes (before after : Rows) (actor : Id) (stamp : Nat) : Bool :=
  (before.map Prod.fst ++ after.map Prod.fst).all (noteAt before after actor stamp)

private theorem noteAt_sound (before after : Rows) (actor : Id) (stamp : Nat) (name : Id)
    (checked : noteAt before after actor stamp name = true) :
    (notes after).1 name = (noteStep (registry before) (registry after) actor stamp (notes before)).1 name ∧
    (notes after).2 name = (noteStep (registry before) (registry after) actor stamp (notes before)).2 name := by
  simp only [noteAt, Bool.and_eq_true, decide_eq_true_eq] at checked
  constructor
  · simpa [noteStep, notes, registry, Function.comp_def] using checked.1
  · change (savedAt after name).map Saved.spec =
      Repairs.IncarnationReplay.advance (registry before) (registry after) actor stamp (notes before).2 name
    rw [checked.2, Repairs.IncarnationReplay.advance, ← saved_projects before, ← saved_projects after]
    by_cases owns : name = actor
    · subst name
      cases atName : savedAt after actor with
      | nil => simp [expectedSaved, atName]
      | cons head tail =>
        simp only [expectedSaved, atName, List.map_cons, Saved.spec, List.length_cons, List.length_map,
          notes, ↓reduceIte]
        split <;> rfl
    · simp [expectedSaved, owns, notes]

theorem checkNotes_sound (before after : Rows) (actor : Id) (stamp : Nat)
    (checked : checkNotes before after actor stamp = true) :
    notes after = noteStep (registry before) (registry after) actor stamp (notes before) := by
  have test (name : Id) : noteAt before after actor stamp name = true := by
    by_cases present : name ∈ before.map Prod.fst ++ after.map Prod.fst
    · exact List.all_eq_true.mp checked name present
    · have missing (rows : Rows) (notListed : name ∉ rows.map Prod.fst) : rows.get name = none := by
        apply List.lookup_eq_none_iff.mpr
        intro pair member
        apply bne_iff_ne.mpr
        intro equal
        exact notListed (equal ▸ List.mem_map_of_mem (f := Prod.fst) member)
      have absentBefore := missing before fun member => present (List.mem_append_left _ member)
      have absentAfter := missing after fun member => present (List.mem_append_right _ member)
      simp [noteAt, live, savedAt, expectedSaved, absentBefore, absentAfter]
  exact Prod.ext (funext fun name => (noteAt_sound before after actor stamp name (test name)).1)
    (funext fun name => (noteAt_sound before after actor stamp name (test name)).2)

structure Proposal where
  request : Request
  rule : Labeled.Rule
  after : Rows

def check (before : Rows) (stamp : Nat) (proposal : Proposal) : Option Event := do
  let (event, rows) ← execute before stamp proposal.request
  if eventRule event = proposal.rule ∧ rows = proposal.after ∧
      checkNotes before rows (eventActor event) stamp then some event else none

/-- Checking the candidate compares the actual event kind and the whole output,
including registry contents, installed views, and birth and capture stamps. -/
theorem check_sound (before : Rows) (stamp : Nat) (proposal : Proposal) (event : Event)
    (accepted : check before stamp proposal = some event) :
    eventRule event = proposal.rule ∧ Repairs.GuardedSuffix.Step program event stamp
      (registry before) (notes before) (registry proposal.after) (notes proposal.after) := by
  cases applied : execute before stamp proposal.request with
  | none => simp [check, applied] at accepted
  | some pair =>
    obtain ⟨actual, rows⟩ := pair
    simp only [check, applied, Option.bind_eq_bind, Option.bind_some] at accepted
    split at accepted
    · rename_i valid
      obtain ⟨rule, rfl, checked⟩ := valid
      cases accepted
      exact ⟨rule, execute_sound _ _ _ _ _ applied, checkNotes_sound _ _ _ _ checked⟩
    · contradiction

def validate (before : Rows) (cut : Nat) : List Proposal → Bool
  | [] => true
  | head :: tail => (check before (cut + 1) head).isSome && validate head.after (cut + 1) tail

def lastRows (before : Rows) : List Proposal → Rows
  | [] => before
  | head :: tail => lastRows head.after tail

private theorem extend_checked (proposals : List Proposal) {cut : Nat} (trace : Trace program cut)
    (before : Rows) (represented : trace.state cut = registry before) (annotated : trace.notes cut = notes before)
    (accepted : validate before cut proposals = true) :
    ∃ full : Trace program (cut + proposals.length),
      full.state (cut + proposals.length) = registry (lastRows before proposals) ∧
      full.notes (cut + proposals.length) = notes (lastRows before proposals) ∧
      (∀ i, i < cut → full.event i = trace.event i) ∧
      (∀ i (inside : i < proposals.length),
        check (lastRows before (proposals.take i)) (cut + i + 1) proposals[i] =
          some (full.event (cut + i))) ∧
      (∀ i, i ≤ cut → full.state i = trace.state i ∧ full.notes i = trace.notes i) ∧
      (∀ i, i ≤ proposals.length →
        full.state (cut + i) = registry (lastRows before (proposals.take i)) ∧
        full.notes (cut + i) = notes (lastRows before (proposals.take i))) := by
  induction proposals generalizing cut before with
  | nil =>
    refine ⟨trace, represented, annotated, fun _ _ => rfl, fun _ impossible => by simp at impossible,
      fun _ _ => ⟨rfl, rfl⟩, ?_⟩
    intro i bounded
    obtain rfl : i = 0 := by simp_all
    exact ⟨represented, annotated⟩
  | cons head tail ih =>
    simp only [validate, Bool.and_eq_true] at accepted
    obtain ⟨event, found⟩ := Option.isSome_iff_exists.mp accepted.1
    have step := (check_sound _ _ _ _ found).2
    rw [← represented, ← annotated] at step
    let next := trace.extendAt (Nat.le_refl cut) step
    have state : next.state (cut + 1) = registry head.after := by
      simp [next, Trace.extendAt, show ¬ cut + 1 ≤ cut by omega]
    have recorded : next.notes (cut + 1) = notes head.after := by
      simp [next, Trace.extendAt, show ¬ cut + 1 ≤ cut by omega]
    obtain ⟨full, endpoint, saved, earlier, journal, earlierCuts, journalCuts⟩ := ih next head.after state recorded accepted.2
    have lengthEq : cut + 1 + tail.length = cut + (head :: tail).length := by simp; omega
    refine lengthEq ▸ ⟨full, endpoint, saved, ?_, ?_, ?_, ?_⟩
    · intro i inside
      exact (earlier i (by omega)).trans (by simp [next, Trace.extendAt, inside])
    · intro i inside
      cases i with
      | zero =>
        have label : full.event cut = event :=
          (earlier cut (by omega)).trans (by simp [next, Trace.extendAt])
        simpa [label] using found
      | succ i =>
        have shifted := journal i (by simpa using inside)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using shifted

    · intro i bounded
      obtain ⟨state, annotations⟩ := earlierCuts i (by omega)
      exact ⟨state.trans (by simp [next, Trace.extendAt, bounded]),
        annotations.trans (by simp [next, Trace.extendAt, bounded])⟩
    · intro i bounded
      cases i with
      | zero =>
        obtain ⟨state, annotations⟩ := earlierCuts cut (by omega)
        exact ⟨state.trans (by simpa [next, Trace.extendAt] using represented),
          annotations.trans (by simpa [next, Trace.extendAt] using annotated)⟩
      | succ i =>
        have shifted := journalCuts i (by simpa using bounded)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using shifted

/-- An accepted journal from the empty runtime has a guarded trace with the
concrete final registry, live birth and saved-capture annotations, and
exact event at every accepted journal position. -/
theorem validated_trace (proposals : List Proposal) (accepted : validate [] 0 proposals = true) :
    ∃ full : Trace program proposals.length,
      full.state proposals.length = registry (lastRows [] proposals) ∧
      full.notes proposals.length = notes (lastRows [] proposals) ∧
      (∀ i (inside : i < proposals.length),
        check (lastRows [] (proposals.take i)) (i + 1) proposals[i] = some (full.event i)) ∧
      (∀ i, i ≤ proposals.length →
        full.state i = registry (lastRows [] (proposals.take i)) ∧
        full.notes i = notes (lastRows [] (proposals.take i))) := by
  let empty : Trace program 0 := ⟨fun _ _ => none, fun _ => notes [], fun _ => .lifecycle .begin "",
    rfl, rfl, fun _ bound => False.elim (Nat.not_lt_zero _ bound)⟩
  have extended := extend_checked proposals empty [] rfl rfl accepted
  rw [Nat.zero_add proposals.length] at extended
  obtain ⟨full, endpoint, saved, _, journal, _, cuts⟩ := extended
  exact ⟨full, endpoint, saved, by simpa only [Nat.zero_add] using journal,
    by simpa only [Nat.zero_add] using cuts⟩

private def mayBegin (rows : Rows) (row : Row) : Bool :=
  !row.retired && row.declaration.requires.all fun key => rows.any fun pair => offer rows key pair.1

def quiet (rows : Rows) : Bool := allRows rows fun name row =>
  match row.status with
  | .inactive => !mayBegin rows row
  | .active _ view => target rows name row view
  | _ => false

theorem quiet_sound (rows : Rows) (checked : quiet rows = true) : Progress.Quiet (registry rows) := by
  intro name fiber present
  obtain ⟨row, found, rfl⟩ := Option.map_eq_some_iff.mp present
  have ready := (allRows_iff ..).mp checked name row found
  cases phase : row.status with
  | reloading | unloading => simp [phase] at ready
  | active stack view =>
    have valid : target rows name row view = true := by simpa only [phase] using ready
    simpa only [Row.spec, phase, Status.spec] using (target_spec rows name row view found).mp valid
  | inactive =>
    simp only [Row.spec, phase, Status.spec]
    intro view targets
    have source : registry rows name = some (row.spec name) := by simp [registry, found]
    rw [Calculus.Target, source] at targets
    obtain ⟨still, offers⟩ := targets
    have canBegin : mayBegin rows row = true := by
      simp only [mayBegin, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨still, ?_⟩
      apply List.all_eq_true.mpr
      intro key member
      have provider := offers key (List.contains_iff_mem.mpr member)
      have enabled : offer rows key (view key) = true := by
        apply (offer_spec ..).mpr
        cases selected : registry rows (view key)
        · simp [selected] at provider
        · simpa only [selected] using provider
      have occupied : (rows.lookup (view key)).isSome = true := by
        cases selected : rows.get (view key)
        · simp [offer, selected] at enabled
        · exact Option.isSome_of_eq_some selected
      obtain ⟨pair, listed, same⟩ := List.lookup_isSome_iff.mp occupied
      exact List.any_eq_true.mpr ⟨pair, listed, by simpa only [← beq_iff_eq.mp same] using enabled⟩
    simp [phase, canBegin] at ready

end CordisRuntime
