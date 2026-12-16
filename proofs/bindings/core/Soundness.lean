import Bridge

namespace CordisClojure
open Cordis Cordis.Repairs
variable {V : Type}

/-- Every successful source stage lands the same value, inverse, continuation
    and registry as the corresponding primitive in the paper. -/
theorem source_landing {p : Program V} {s : State V} (wi : WellIndexed s) {a pc row n draw hit}
    (found : s.rows a = some row) (h : SourceLanding p s a pc row n draw hit) : Landing p s a pc n draw hit := by
  unfold SourceLanding at h
  cases action : (p pc).action with
  | unit => rw [action] at h; subst hit; exact .unit action
  | provide k x =>
    rw [action] at h; obtain ⟨⟨permit, clear⟩, rfl⟩ := h
    exact .provide row k x action found permit (Classical.not_not.mp clear)
  | operate k run =>
    rw [action] at h
    obtain ⟨owner, old, located, new, inv, result, ok, rfl⟩ := h
    exact .operate k run owner old new inv result action located ok
  | instantiate d =>
    rw [action] at h; obtain ⟨child, chosen, room, rfl⟩ := h
    exact .instantiate d child action chosen (by simp [found]) ((reflected_insertable wi ..).mp room)

/-- With a typed instruction at this label, the source accepts each of the
    four legal landings for the chosen draw and computes its full result. -/
theorem source_landing_iff {p : Program V} {s : State V} (wi : WellIndexed s) {a pc row n draw hit}
    (found : s.rows a = some row) :
    SourceLanding p s a pc row n draw hit ↔ Landing p s a pc n draw hit := by
  refine ⟨source_landing wi found, ?_⟩
  intro land
  cases land with
  | unit action => simp [SourceLanding, action]
  | provide r k x action resident permit vacant =>
    have eq := Option.some.inj (found.symm.trans resident)
    subst r
    simp [SourceLanding, action, permit, vacant]
  | operate k run b old new inv outcome action loc ok =>
    simp only [SourceLanding, action]
    exact ⟨b, old, loc, new, inv, outcome, ok, rfl⟩
  | instantiate d child action chosen _ room =>
    simp only [SourceLanding, action]
    exact ⟨child, chosen, (reflected_insertable wi ..).mpr room, rfl⟩

private theorem control_book {s m : Rows V} {a n phase} (born : BirthUpdate s m n)
    (stack : stackAt m = stackAt s) (present : m a ≠ none)
    (actor : phase.accumulator = [] ∨ phase.accumulator = stackAt s a ∨
             ∃ token, phase.accumulator = ⟨token, n⟩ :: stackAt s a) :
    BirthUpdate s (control m a phase) n ∧ StackUpdate s (control m a phase) a n := by
  obtain ⟨r, found⟩ := Option.ne_none_iff_exists'.mp present
  refine ⟨transfer_birth_update born (birth_control ..), ?_, ?_⟩
  · intro q ne; rw [stack_control_other _ ne, stack]
  · rwa [stack_control_at found]

private theorem record_control {s m : Rows V} {a n phase} (born : BirthUpdate s m n)
    (stack : stackAt m = stackAt s) (present : m a ≠ none)
    (actor : phase.accumulator = [] ∨ phase.accumulator = stackAt s a ∨
             ∃ token, phase.accumulator = ⟨token, n⟩ :: stackAt s a) :
    notes (control m a phase) = Vestigial.noteStep (registry s) (registry (control m a phase)) a n (notes s) := by
  obtain ⟨births, stacks⟩ := control_book born stack present actor
  exact record_exact births stacks

private theorem word_at {s : Rows V} {a row} (h : s a = some row) :
    stackAt s a = row.stack := by simp [stackAt, Row.stack, h]

private theorem pushed {s : Rows V} {a row} (h : s a = some row) (tok : Token V) (n : Nat) :
    ∃ token, (⟨tok, n⟩ : Capture V) :: row.stack = ⟨token, n⟩ :: stackAt s a :=
  ⟨tok, by rw [word_at h]⟩

private theorem wellIndexed_sourceLanded {p : Program V} {s : State V} (wi : WellIndexed s)
    {a pc row n draw hit} {phase : LandPhase}
    (found : s.rows a = some row)
    (hcomm : row.phase.committed = some row.view)
    (land : Landing p s a pc n draw hit) :
    WellIndexed (sourceLanded hit a row n phase) := by
  have wi' := land.wellIndexed wi
  obtain ⟨row', found', sameComm⟩ := land.row_phase found
  apply wellIndexed_control_same_view wi' found'
  cases phase <;> exact (sameComm.trans hcomm).symm

/-- A single source cut preserves `WellIndexed` and has both the native successor and its exact cut notes. -/
theorem source_step {p : Program V} {s t : State V} {n cmd} (wi : WellIndexed s) (h : SourceMove p s n cmd t) :
    WellIndexed t ∧ GuardedSuffix.Step p cmd.event n (registry s.rows) (notes s.rows) (registry t.rows) (notes t.rows) := by
  cases cmd <;> simp only [SourceMove, reflected_insertable wi, reflected_removable wi,
    reflected_target, reflected_relied wi, reflected_rewind] at h

  case insert a d =>
    obtain ⟨room, rfl⟩ := h
    refine ⟨wellIndexed_plant wi room none n, ⟨insertable_spec room (by simp), registry_plant ..⟩,
      record_exact (plant_birth_update room.1 d none n) ?_⟩
    have stacks := stack_plant s.rows room.1 d none n
    exact ⟨fun q _ => congrFun stacks q, .inr (.inl (congrFun stacks a))⟩
  case retire a =>
    obtain ⟨row, found, rfl⟩ := h
    refine ⟨wellIndexed_retire wi a, ⟨by change registry s.rows a ≠ none; simp [found], registry_retire ..⟩,
      record_exact (same_birth_update (birth_retire ..) n) ?_⟩
    exact ⟨fun q _ => congrFun (stack_retire s.rows a) q, .inr (.inl (congrFun (stack_retire s.rows a) a))⟩
  case remove a =>
    obtain ⟨row, found, ready, rfl⟩ := h
    refine ⟨wellIndexed_erase wi found ready.2.1, ⟨removable_spec found ready, registry_erase ..⟩,
      record_exact (erase_birth_update s.rows a n) ⟨?_, ?_⟩⟩
    · intro q ne; change q ≠ a at ne; simp [eraseState, erase, setAt, stackAt, ne]
    · exact .inl (by simp [eraseState, erase, setAt, stackAt, Command.event, Vestigial.eventActor, OrchestrationSorting.Command.actor])
  case begin a v =>
    obtain ⟨row, found, ⟨phase, _, valid⟩, rfl⟩ := h
    refine ⟨wellIndexed_begin wi found phase v, ?_, ?_⟩
    · simp only [beginState, registry_control]
      exact Labeled.Step.begin _ a row.bare v (registry_at found) (by simp [Row.bare, phase, barePhase])
        (by change registry s.rows a ≠ none; simp [found]) ((target_spec found).mp valid)
    · exact record_control (same_birth_update rfl n) rfl (by simp [found]) (.inl rfl)
  case iter a draw =>
    obtain ⟨row, found, ⟨phase, valid⟩, hit, source, continues, rfl⟩ := h
    obtain ⟨code, next⟩ := Option.ne_none_iff_exists'.mp continues
    have land := source_landing wi found source
    have native := land.native
    rw [next] at native
    obtain ⟨born, stacks, present⟩ := land.books (by simp [found])
    have hcomm : row.phase.committed = some row.view := by rw [phase]; rfl
    refine ⟨wellIndexed_sourceLanded wi found hcomm land, ?_, ?_⟩
    · simp only [sourceLanded, controlState, registry_control, barePhase, List.map_cons, next, Option.getD_some]
      exact Labeled.Step.iter _ _ _ row.bare row.pc _ _ _ _ (registry_at found) (congrArg barePhase phase)
        ((target_spec found).mp valid) native
    · exact record_control born stacks present (.inr (.inr (pushed found hit.undo n)))
  case finish a draw =>
    obtain ⟨row, found, ⟨phase, valid⟩, hit, source, terminal, rfl⟩ := h
    have land := source_landing wi found source
    have native := land.native
    rw [terminal] at native
    obtain ⟨born, stacks, present⟩ := land.books (by simp [found])
    have hcomm : row.phase.committed = some row.view := by rw [phase]; rfl
    refine ⟨wellIndexed_sourceLanded wi found hcomm land, ?_, ?_⟩
    · simp only [sourceLanded, controlState, registry_control, barePhase, List.map_cons]
      exact Labeled.Step.finish _ _ _ row.bare row.pc _ _ _ (registry_at found) (congrArg barePhase phase)
        ((target_spec found).mp valid) native
    · exact record_control born stacks present (.inr (.inr (pushed found hit.undo n)))
  case divert a =>
    obtain ⟨row, found, ⟨phase, stale⟩, rfl⟩ := h
    have sameComm : (Calculus.Phase.unloading row.stack row.view : Phase V).committed = row.phase.committed := by
      rw [phase]; rfl
    refine ⟨wellIndexed_control_same_view wi found sameComm, ?_, ?_⟩
    · simp only [controlState, registry_control]
      exact Labeled.Step.divert _ _ a row.bare row.pc _ _ [] (registry_at found) (congrArg barePhase phase)
        (fun t => stale ((target_spec found).mpr t)) (.inl ⟨rfl, rfl⟩)
    · exact record_control (same_birth_update rfl n) rfl (by simp [found]) (.inr (.inl (word_at found).symm))
  case divertLand a draw =>
    obtain ⟨row, found, ⟨phase, stale⟩, hit, source, rfl⟩ := h
    have land := source_landing wi found source
    obtain ⟨born, stacks, present⟩ := land.books (by simp [found])
    have hcomm : row.phase.committed = some row.view := by rw [phase]; rfl
    refine ⟨wellIndexed_sourceLanded wi found hcomm land, ?_, ?_⟩
    · simp only [sourceLanded, controlState, registry_control, barePhase, List.map_cons]
      exact Labeled.Step.divert _ _ a row.bare row.pc _ _ [hit.undo] (registry_at found) (congrArg barePhase phase)
        (fun t => stale ((target_spec found).mpr t)) (.inr ⟨_, _, land.native, rfl⟩)
    · exact record_control born stacks present (.inr (.inr (pushed found hit.undo n)))
  case leave a =>
    obtain ⟨row, found, ⟨phase, stale⟩, rfl⟩ := h
    have sameComm : (Calculus.Phase.unloading row.stack row.view : Phase V).committed = row.phase.committed := by
      rw [phase]; rfl
    refine ⟨wellIndexed_control_same_view wi found sameComm, ?_, ?_⟩
    · simp only [controlState, registry_control]
      exact Labeled.Step.leave _ _ row.bare _ _ (registry_at found) (congrArg barePhase phase) (fun t => stale ((target_spec found).mpr t))
    · exact record_control (same_birth_update rfl n) rfl (by simp [found]) (.inr (.inl (word_at found).symm))
  case unload a =>
    obtain ⟨row, found, ⟨phase, unrelied⟩, rfl⟩ := h
    have wiRew := rewind_wellIndexed wi row.stack
    obtain ⟨row', found', sameComp, samePhase⟩ := rewind_row_structure s.rows row.stack a row found
    have comm' : row'.phase.committed = some row.view := by rw [samePhase, phase]; rfl
    refine ⟨wellIndexed_unload wiRew found' sameComp comm', ?_, ?_⟩
    · refine ⟨row.bare, row.view, registry_at found, ?_, fun relied => unrelied ((relied_spec ..).mpr relied), ?_⟩
      · change barePhase row.phase = .unloading ((stackAt s.rows a).map _) _
        rw [word_at found]; exact congrArg barePhase phase
      · simp only [unloadState, registry_control, rewind_registry, ← word_at found]; rfl
    · have alive := present_of_birth (rewind_birth s.rows row.stack) (a := a) (by simp [found])
      exact record_control (same_birth_update (rewind_birth s.rows row.stack) n) (rewind_stack s.rows row.stack) alive (.inl rfl)

inductive Run (p : Program V) : Nat → State V → Prop
  | start : Run p 0 initialState
  | step {clock s t cmd} : Run p clock s → SourceMove p s (clock + 1) cmd t → Run p (clock + 1) t

/-- Every finite run from the empty Clojure cut preserves `WellIndexed` and is a guarded paper
    history with the same final registry, incarnation births and saved inverse words. -/
theorem history {p : Program V} {clock s} (run : Run p clock s) :
    WellIndexed s ∧ ∃ tr : GuardedHistory.Trace p clock, tr.state clock = registry s.rows ∧ tr.notes clock = notes s.rows := by
  induction run with
  | start =>
    exact ⟨wellIndexed_initial,
      ⟨fun _ _ => none, fun _ => (fun _ => none, fun _ => []), fun _ => .lifecycle .leave default,
       rfl, rfl, by omega⟩, rfl, rfl⟩
  | @step clock s t cmd _ move ih =>
    obtain ⟨wi, tr, state, recorded⟩ := ih
    obtain ⟨wi', next⟩ := source_step wi move
    rw [← state, ← recorded] at next
    have past : ¬ clock + 1 ≤ clock := by omega
    exact ⟨wi', tr.extendAt (Nat.le_refl clock) next, by simp [GuardedHistory.Trace.extendAt, past],
      by simp [GuardedHistory.Trace.extendAt, past]⟩

theorem invariants {p : Program V} {clock s} (run : Run p clock s) :
    Safety.Owned (registry s.rows) ∧ WellFormed.Disjoint (registry s.rows) ∧ Safety.ParentClosed (registry s.rows) := by
  obtain ⟨_, tr, state, _⟩ := history run
  rw [← state]
  have ⟨owned, disjoint⟩ := tr.ownership clock (Nat.le_refl _)
  exact ⟨owned, disjoint, tr.parent_closed clock (Nat.le_refl _)⟩

end CordisClojure
