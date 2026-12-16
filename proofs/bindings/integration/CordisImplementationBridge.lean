import Cordis.PaperLiveTrace
import Cordis.PaperLiveSupport
import PaperCordis.Repairs.EntangledCleanupBoundary
import PaperCordis.Repairs.GuardedCanonicalSchedule
import PaperCordis.Repairs.GuardedConfluence
import PaperCordis.Repairs.SupportLinearization
import PaperCordis.AxiomAudit

/-! Project the implementation's ordinary indexed registry into the paper
calculus. The companion model has no failure field; the structural rules
otherwise retain their original names, declarations, tables, and saved words. -/
namespace CordisImplementationBridge
universe u

variable {Name Key Value Code Error : Type u}

local notation "SourceUndo" => Cordis.Stages.Inverse Name Key Value
local notation "PaperUndo" => PaperCordis.Stages.Inverse Name Key Value
local notation "SourcePhase" => Cordis.Calculus.Phase Name Key Code SourceUndo
local notation "PaperPhase" => PaperCordis.Calculus.Phase Name Key Code PaperUndo
local notation "SourceFiber" => Cordis.Calculus.Fiber Name Key Value Code SourceUndo Error
local notation "PaperFiber" => PaperCordis.Calculus.Fiber Name Key Value Code PaperUndo Error
local notation "Source" => Cordis.Calculus.Registry Name Key Value Code SourceUndo Error
local notation "Paper" => PaperCordis.Calculus.Registry Name Key Value Code PaperUndo Error
local notation "SourceProgram" => Code → Cordis.Stages.Instruction Name Key Value Code Error
local notation "PaperProgram" => Code → PaperCordis.Stages.Instruction Name Key Value Code Error

def component (entry : Cordis.Calculus.Component Key Code) : PaperCordis.Calculus.Component Key Code :=
  ⟨entry.requires, entry.provides, entry.entry⟩

def inverse : SourceUndo → PaperUndo
  | .unit => .unit
  | .restrict owner key => .restrict owner key
  | .operate owner key restore => .operate owner key restore
  | .retire child => .retire child

def phase : SourcePhase → PaperPhase
  | .inactive => .inactive
  | .reloading code stack view => .reloading code (stack.map inverse) view
  | .active stack view => .active (stack.map inverse) view
  | .unloading stack view => .unloading (stack.map inverse) view

def fiber (row : SourceFiber) : PaperFiber :=
  ⟨component row.component, row.parent, row.table, row.retired, phase row.phase⟩

def registry (before : Source) : Paper := fun name => (before name).map fiber

@[simp] theorem registry_at (before : Source) (name : Name) : registry before name = (before name).map fiber := rfl

@[simp] theorem registry_empty : registry (fun _ : Name => (none : Option SourceFiber)) = fun _ => none := rfl

@[simp] theorem registry_absent (before : Source) (name : Name) :
    registry before name = none ↔ before name = none := by
  simp

@[simp] theorem registry_fresh (entry : Cordis.Calculus.Component Key Code) (parent : Option Name) :
    fiber (Cordis.Calculus.fresh entry parent : SourceFiber) = PaperCordis.Calculus.fresh (component entry) parent := rfl

/-- The bridge preserves the binding itself, including its absence. -/
@[simp] theorem registry_tableAt (before : Source) (owner : Name) (key : Key) :
    PaperCordis.StageRecovery.tableAt (registry before) owner key =
      Cordis.StageRecovery.tableAt before owner key := by
  cases found : before owner <;>
    simp [PaperCordis.StageRecovery.tableAt, Cordis.StageRecovery.tableAt, found, fiber]

section RegistryEdits
variable [DecidableEq Name]

@[simp] theorem registry_put (before : Source) (name : Name) (row : SourceFiber) :
    registry (Cordis.Calculus.put before name row) = PaperCordis.Calculus.put (registry before) name (fiber row) := by
  funext actor
  by_cases same : actor = name <;> simp [Cordis.Calculus.put, PaperCordis.Calculus.put, same]

@[simp] theorem registry_erase (before : Source) (name : Name) :
    registry (Cordis.Calculus.erase before name) = PaperCordis.Calculus.erase (registry before) name := by
  funext actor
  by_cases same : actor = name <;> simp [Cordis.Calculus.erase, PaperCordis.Calculus.erase, same]

private theorem registry_modify (before : Source) (name : Name) (change : SourceFiber → SourceFiber)
    (paperChange : PaperFiber → PaperFiber) (agrees : ∀ row, fiber (change row) = paperChange (fiber row)) :
    registry (Cordis.Calculus.modify before name change) =
      PaperCordis.Calculus.modify (registry before) name paperChange := by
  funext actor
  by_cases same : actor = name
  · subst actor
    simp only [registry_at, Cordis.Calculus.modify, PaperCordis.Calculus.modify]
    cases before name with
    | none => rfl
    | some row => simp [agrees]
  · simp [Cordis.Calculus.modify, PaperCordis.Calculus.modify, same]

@[simp] theorem registry_retire (before : Source) (name : Name) :
    registry (Cordis.Calculus.retire before name) = PaperCordis.Calculus.retire (registry before) name :=
  registry_modify before name _ _ (fun _ => rfl)

@[simp] theorem registry_mark (before : Source) (name : Name) (newPhase : SourcePhase) :
    registry (Cordis.Calculus.mark before name newPhase) =
      PaperCordis.Calculus.mark (registry before) name (phase newPhase) :=
  registry_modify before name _ _ (fun _ => rfl)

@[simp] theorem registry_write [DecidableEq Key] (before : Source) (owner : Name) (key : Key) (value : Option Value) :
    registry (Cordis.Stages.write before owner key value) = PaperCordis.Stages.write (registry before) owner key value :=
  registry_modify before owner _ _ (fun _ => rfl)

end RegistryEdits

theorem insertable_iff (before : Source) (name : Name) (entry : Cordis.Calculus.Component Key Code)
    (parent : Option Name) : PaperCordis.Calculus.Insertable (registry before) name (component entry) parent ↔
      Cordis.Calculus.Insertable before name entry parent := by
  unfold PaperCordis.Calculus.Insertable Cordis.Calculus.Insertable
  simp only [registry_absent, ne_eq]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro other
  apply forall_congr'
  intro key
  cases found : before other <;> simp [found, fiber, component]

private theorem phase_inactive (current : SourcePhase) :
    phase current = .inactive ↔ current = .inactive := by
  cases current <;> simp [phase]

private theorem phase_available (current : SourcePhase) :
    (phase current).available ↔ current.available := by
  cases current <;> rfl

private theorem phase_committed (current : SourcePhase) :
    (phase current).committed = current.committed := by
  cases current <;> rfl

theorem removable_iff (before : Source) (name : Name) :
    PaperCordis.Calculus.Removable (registry before) name ↔ Cordis.Calculus.Removable before name := by
  unfold PaperCordis.Calculus.Removable Cordis.Calculus.Removable
  cases found : before name with
  | none => simp [found]
  | some row =>
    simp only [registry_at, found, Option.map_some]
    change (_ ∧ phase row.phase = .inactive ∧ _ ∧ _) ↔ (_ ∧ row.phase = .inactive ∧ _ ∧ _)
    rw [phase_inactive]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply forall_congr'
    intro child
    cases before child <;> simp [fiber]

theorem target_iff (before : Source) (name : Name) (view : Key → Name) :
    PaperCordis.Calculus.Target (registry before) name view ↔ Cordis.Calculus.Target before name view := by
  unfold PaperCordis.Calculus.Target Cordis.Calculus.Target
  cases found : before name with
  | none => simp [found]
  | some row =>
    simp only [registry_at, found, Option.map_some]
    change (row.retired = false ∧ _) ↔ (row.retired = false ∧ _)
    apply and_congr_right
    intro _
    apply forall_congr'
    intro key
    cases before (view key) <;> simp [fiber, component, phase_available]

theorem relied_iff (before : Source) (name : Name) :
    PaperCordis.Calculus.Relied (registry before) name ↔ Cordis.Calculus.Relied before name := by
  unfold PaperCordis.Calculus.Relied Cordis.Calculus.Relied
  apply exists_congr
  intro other
  simp only [registry_at]
  cases before other with
  | none => simp
  | some row =>
    simp only [Option.map_some, fiber, component, phase_committed]
    cases row.phase.committed <;> rfl

theorem quiet_iff (before : Source) :
    PaperCordis.Progress.Quiet (registry before) ↔ Cordis.Progress.Quiet before := by
  constructor
  · intro quiet name row found
    have atName := quiet name (fiber row) (by simp [found])
    cases current : row.phase <;> simp [fiber, phase, current, target_iff] at atName ⊢ <;> exact atName
  · intro quiet name row found
    obtain ⟨source, present, rfl⟩ := Option.map_eq_some_iff.mp found
    have atName := quiet name source present
    cases current : source.phase <;> simp [fiber, phase, current, target_iff] at atName ⊢ <;> exact atName

theorem binding_owner (before : Source) (name : Name) (key : Key) :
    PaperCordis.Stages.bindingOwner (registry before) name key = Cordis.Stages.bindingOwner before name key := by
  unfold PaperCordis.Stages.bindingOwner Cordis.Stages.bindingOwner
  simp only [registry_at]
  cases before name <;> simp [fiber, component, phase_committed]

theorem location (before : Source) (name : Name) (key : Key) :
    PaperCordis.Stages.location (registry before) name key = Cordis.Stages.location before name key := by
  unfold PaperCordis.Stages.location Cordis.Stages.location
  rw [binding_owner]
  cases Cordis.Stages.bindingOwner before name key with
  | none => rfl
  | some owner =>
    simp only [Option.bind_some, registry_at]
    cases before owner <;> rfl

def action : Cordis.Stages.Action Name Key Value Code Error → Option (PaperCordis.Stages.Action Name Key Value Code Error)
  | .unit => some .unit
  | .provide key value => some (.provide key value)
  | .operate key run => some (.operate key run)
  | .instantiate entry => some (.instantiate (component entry))
  | .raise _ => none

def outcome : Cordis.Stages.Outcome Name Value → PaperCordis.Stages.Outcome Name Value
  | .unit => .unit
  | .value value => .value value
  | .child name => .child name

/-- Callback interpretation for source instructions that belong to the
ordinary calculus. Failure-only instructions are outside this agreement. -/
def ProgramAgreement (source : SourceProgram) (paper : PaperProgram) : Prop :=
  ∀ code, (action (source code).action).isSome →
    action (source code).action = some (paper code).action ∧
    ∀ result, (paper code).next (outcome result) = (source code).next result

section Rules
variable [DecidableEq Name] [DecidableEq Key]

theorem performed {source : SourceProgram} {paper : PaperProgram} (agrees : ProgramAgreement source paper)
    {actor : Name} {code : Code} {before after : Source} {token : SourceUndo} {result : Cordis.Stages.Outcome Name Value}
    (step : Cordis.Stages.Performed source actor code before after token result) :
    PaperCordis.Stages.Performed paper actor code (registry before) (registry after) (inverse token) (outcome result) := by
  have head {code : Code} {chosen : Cordis.Stages.Action Name Key Value Code Error}
      {expected : PaperCordis.Stages.Action Name Key Value Code Error}
      (selected : (source code).action = chosen) (translated : action chosen = some expected) : (paper code).action = expected := by
    have agreement := (agrees code (by simp [selected, translated])).1
    rw [selected, translated] at agreement
    exact Option.some.inj agreement.symm
  cases step with
  | unit _ _ _ selected => exact .unit _ _ _ (head selected rfl)
  | provide _ _ _ row key value selected found declared vacant =>
    rw [registry_write]
    exact .provide _ _ _ (fiber row) key value (head selected rfl) (by simp [found]) declared vacant
  | operate _ _ _ key run owner value changed restore returned selected bound ran =>
    rw [registry_write]
    exact .operate _ _ _ key run owner value changed restore returned (head selected rfl) (by rwa [location]) ran
  | instantiate _ _ _ entry child selected ready =>
    rw [registry_put, registry_fresh]
    exact .instantiate _ _ _ (component entry) child (head selected rfl) ((insertable_iff _ _ _ _).mpr ready)

theorem land {source : SourceProgram} {paper : PaperProgram} (agrees : ProgramAgreement source paper)
    {actor : Name} {code : Code} {before after : Source} {token : SourceUndo} {next : Option Code}
    (step : Cordis.Stages.Land source actor code before after token next) :
    PaperCordis.Stages.Land paper actor code (registry before) (registry after) (inverse token) next := by
  obtain ⟨result, native, continuation⟩ := (Cordis.Stages.land_iff_performed source).mp step
  have supported : (action (source code).action).isSome := by
    cases native <;> simp_all [action]
  have nextEq := ((agrees code supported).2 result).trans continuation
  exact nextEq ▸ (performed agrees native).toLand paper

open PaperCordis.Repairs
open PaperCordis.Repairs.GuardedHistory (eventRule)

local notation "Event" => PaperCordis.Repairs.LegalHistory.Event Name Key Code
local notation "Notes" => PaperCordis.Repairs.Vestigial.CutNotes Name Key Value

def ruleLabel : Cordis.Labeled.Rule → PaperCordis.Labeled.Rule
  | .insert => .insert
  | .retire => .retire
  | .remove => .remove
  | .begin => .begin
  | .iter => .iter
  | .finish => .finish
  | .divert => .divert
  | .leave => .leave
  | .unload => .unload

def eventAt (rule : Cordis.Labeled.Rule) (actor : Name) (after : Source) : Event :=
  match rule with
  | .insert => match after actor with
    | some row => .command (.insert actor (component row.component))
    | none => .lifecycle .begin actor
  | .retire => .command (.retire actor)
  | .remove => .command (.remove actor)
  | .begin => .lifecycle .begin actor
  | .iter => .lifecycle .iter actor
  | .finish => .lifecycle .finish actor
  | .divert => .lifecycle .divert actor
  | .leave => .lifecycle .leave actor
  | .unload => .lifecycle .unload actor

def savedWord (before : Source) (actor : Name) : List SourceUndo :=
  ((before actor).map (fun row => row.phase.accumulator)).getD []

/-- At a real unload, compare the implementation's interpreted cleanup
with replay of the annotations recorded by the companion model. -/
def CleanupAgreement (before : Source) (actor : Name) (notes : Notes) : Prop :=
  registry (Cordis.Calculus.discharge Cordis.Stages.undo (savedWord before actor) before) =
    IncarnationReplay.replay notes.1 (notes.2 actor) (registry before)

private theorem registry_undo (token : SourceUndo) (before : Source) :
    registry (Cordis.Stages.undo token before) = PaperCordis.Stages.undo (inverse token) (registry before) := by
  cases token with
  | unit => rfl
  | restrict owner key => exact registry_write before owner key none
  | operate => exact registry_modify before _ _ _ (fun _ => rfl)
  | retire child => exact registry_retire before child

private theorem registry_discharge (word : List SourceUndo) (before : Source) :
    registry (Cordis.Calculus.discharge Cordis.Stages.undo word before) =
      PaperCordis.Calculus.discharge PaperCordis.Stages.undo (word.map inverse) (registry before) := by
  induction word generalizing before with
  | nil => rfl
  | cons token tail ih =>
    change registry (Cordis.Calculus.discharge Cordis.Stages.undo tail (Cordis.Stages.undo token before)) =
      PaperCordis.Calculus.discharge PaperCordis.Stages.undo (tail.map inverse)
        (PaperCordis.Stages.undo (inverse token) (registry before))
    rw [ih, registry_undo]

omit [DecidableEq Name] [DecidableEq Key] in
theorem saved_word_projection (before : Source) (actor : Name) :
    PaperCordis.PartialReplayRegistry.saved (registry before) actor = (savedWord before actor).map inverse := by
  unfold PaperCordis.PartialReplayRegistry.saved savedWord
  simp only [registry_at]
  cases before actor with
  | none => rfl
  | some row =>
    cases shape : row.phase <;>
      simp [fiber, phase, shape, Cordis.Calculus.Phase.accumulator, PaperCordis.Calculus.Phase.accumulator]

omit [DecidableEq Key] in
private theorem retire_inert {state : Paper} {name : Name}
    (inert : (state name).map PaperCordis.Calculus.Fiber.retired ≠ some false) :
    PaperCordis.Calculus.retire state name = state := by
  funext other
  by_cases same : other = name
  · subst other
    cases found : state name with
    | none => simp [PaperCordis.Calculus.retire, PaperCordis.Calculus.modify, found]
    | some row =>
      have retired : row.retired = true := by
        cases flag : row.retired with
        | false => exact False.elim (inert (by simp [found, flag]))
        | true => rfl
      simp [PaperCordis.Calculus.retire, PaperCordis.Calculus.modify, found, ← retired]
  · simp [PaperCordis.Calculus.retire, PaperCordis.Calculus.modify, same]

private theorem replay_eq_discharge (state : Paper) (live : Name → Option Nat)
    (word : List (IncarnationReplay.Capture Name Key Value))
    (guard : ∀ capture ∈ word, ∀ child, capture.token = .retire child →
      (state child).map PaperCordis.Calculus.Fiber.retired = some false → live child = some capture.index) :
    IncarnationReplay.replay live word state =
      PaperCordis.Calculus.discharge PaperCordis.Stages.undo (word.map IncarnationReplay.Capture.token) state := by
  induction word generalizing state with
  | nil => rfl
  | cons capture tail ih =>
    have first : capture.apply live state = PaperCordis.Stages.undo capture.token state := by
      rcases capture with ⟨token, index⟩
      cases token with
      | unit | restrict | operate => rfl
      | retire child =>
        by_cases matchesBirth : live child = some index
        · simp [IncarnationReplay.Capture.apply, PaperCordis.Stages.undo, matchesBirth]
        · have inert : (state child).map PaperCordis.Calculus.Fiber.retired ≠ some false :=
            fun active => matchesBirth (guard _ List.mem_cons_self child rfl active)
          simp [IncarnationReplay.Capture.apply, PaperCordis.Stages.undo, matchesBirth, retire_inert inert]
    have rest entry (member : entry ∈ tail) child (retirement : entry.token = .retire child)
        (active : (capture.apply live state child).map PaperCordis.Calculus.Fiber.retired = some false) :
        live child = some entry.index := by
      rw [capture.retired] at active
      obtain ⟨row, present, flag⟩ := Option.map_eq_some_iff.mp active
      have oldFlag : row.retired = false := (Bool.or_eq_false_iff.mp flag).1
      exact guard entry (List.mem_cons_of_mem _ member) child retirement (by simp [present, oldFlag])
    change IncarnationReplay.replay live tail (capture.apply live state) =
      PaperCordis.Calculus.discharge PaperCordis.Stages.undo (tail.map IncarnationReplay.Capture.token)
        (PaperCordis.Stages.undo capture.token state)
    rw [ih _ rest, first]

/-- A stale capture is harmless if the public name is absent or already
retired. A currently unretired row must identify the captured birth. -/
theorem cleanup_of_live_captures (before : Source) (actor : Name) (notes : Notes)
    (recorded : GuardedSuffix.SavedWordsAgree (registry before) notes)
    (identifies : ∀ capture ∈ notes.2 actor, ∀ child, capture.token = .retire child →
      (before child).map Cordis.Calculus.Fiber.retired = some false → notes.1 child = some capture.index) :
    CleanupAgreement before actor notes := by
  unfold CleanupAgreement
  rw [registry_discharge, replay_eq_discharge, recorded actor, saved_word_projection]
  intro capture member child retirement active
  apply identifies capture member child retirement
  simpa [Option.map_map, Function.comp_def, fiber] using active

theorem transition_of_native_step {source : SourceProgram} {paper : PaperProgram}
    (agrees : ProgramAgreement source paper) {before after : Source} {rule : Cordis.Labeled.Rule}
    {actor : Name} (step : Cordis.Labeled.Step source rule actor before after) (notes : Notes)
    (rootOnly : rule = .insert → ∀ row, after actor = some row → row.parent = none)
    (recorded : GuardedSuffix.SavedWordsAgree (registry before) notes)
    (cleanup : rule = .unload → CleanupAgreement before actor notes) :
    let event := eventAt rule actor after
    eventRule event = ruleLabel rule ∧ Vestigial.eventActor event = actor ∧
      GuardedSuffix.Transition paper notes event (registry before) (registry after) := by
  cases step with
  | insert before actor entry parent ready =>
    have root : parent = none := rootOnly rfl _ (Cordis.Calculus.put_self _ _ _)
    subst parent
    simp only [eventAt, Cordis.Calculus.put_self]
    refine ⟨rfl, rfl, (insertable_iff _ _ _ _).mpr ready, ?_⟩
    simp only [registry_put, registry_fresh, PaperCordis.OrchestrationSorting.Command.apply]
    rfl
  | retire before actor present =>
    exact ⟨rfl, rfl, fun absent => present ((registry_absent _ _).mp absent), registry_retire _ _⟩
  | remove before actor ready =>
    exact ⟨rfl, rfl, (removable_iff _ _).mpr ready, registry_erase _ _⟩
  | begin before actor row view found inactive _ target =>
    have present : registry before actor = some (fiber row) := by simp [found]
    have started : PaperCordis.Labeled.Step paper .begin actor (registry before)
        (registry (Cordis.Calculus.mark before actor (.reloading row.component.entry [] view))) := by
      rw [registry_mark]
      exact .begin _ _ _ view present (by simp [fiber, inactive, phase]) (by simp [found]) ((target_iff _ _ _).mpr target)
    exact ⟨rfl, rfl, started⟩
  | iter before middle actor row code stack view token next found loading target ran =>
    have landed := land agrees ran
    have loading' : (fiber row).phase = .reloading code (stack.map inverse) view := by
      simp [fiber, loading, phase]
    refine ⟨rfl, rfl, ?_⟩
    change PaperCordis.Labeled.Step paper .iter actor _ _
    rw [registry_mark]
    exact .iter _ _ _ _ _ _ _ _ _ (by simp [found]) loading' ((target_iff _ _ _).mpr target) landed
  | finish before middle actor row code stack view token found loading target ran =>
    have landed := land agrees ran
    have loading' : (fiber row).phase = .reloading code (stack.map inverse) view := by
      simp [fiber, loading, phase]
    refine ⟨rfl, rfl, ?_⟩
    change PaperCordis.Labeled.Step paper .finish actor _ _
    rw [registry_mark]
    exact .finish _ _ _ _ _ _ _ _ (by simp [found]) loading' ((target_iff _ _ _).mpr target) landed
  | divert before middle actor row code stack view tail found loading stale alternative =>
    have loading' : (fiber row).phase = .reloading code (stack.map inverse) view := by
      simp [fiber, loading, phase]
    refine ⟨rfl, rfl, ?_⟩
    change PaperCordis.Labeled.Step paper .divert actor _ _
    rw [registry_mark]
    simp only [phase, List.map_append]
    apply PaperCordis.Labeled.Step.divert _ _ _ _ _ _ _ _ (by simp [found]) loading' (fun target => stale ((target_iff _ _ _).mp target))
    rcases alternative with ⟨rfl, rfl⟩ | ⟨token, next, ran, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨inverse token, next, land agrees ran, rfl⟩
  | leave before actor row stack view found active stale =>
    have active' : (fiber row).phase = .active (stack.map inverse) view := by
      simp [fiber, active, phase]
    refine ⟨rfl, rfl, ?_⟩
    change PaperCordis.Labeled.Step paper .leave actor _ _
    rw [registry_mark]
    exact .leave _ _ _ _ _ (by simp [found]) active' (fun target => stale ((target_iff _ _ _).mp target))
  | unload before actor row stack view found unloading free =>
    have present : registry before actor = some (fiber row) := by simp [found]
    have annotated := recorded actor
    simp [PaperCordis.PartialReplayRegistry.saved, found, fiber, unloading, phase, PaperCordis.Calculus.Phase.accumulator] at annotated
    have replay := cleanup rfl
    unfold CleanupAgreement at replay
    simp [savedWord, found, unloading, Cordis.Calculus.Phase.accumulator] at replay
    refine ⟨rfl, rfl, fiber row, view, present, ?_, fun users => free ((relied_iff _ _).mp users), ?_⟩
    · simpa only [fiber, unloading, phase] using
        congrArg (fun word => PaperCordis.Calculus.Phase.unloading word view) annotated.symm
    · rw [registry_mark, replay]
      rfl

/-- A landing in the total implementation model must be backed by an
actual primitive evaluation. The stack growth discriminates a landing
followed by Divert from a Divert that never starts a primitive. -/
def CommittedHeadsSucceed (model : Cordis.PaperTotal.Model Name Key Value Code Error)
    (rule : Cordis.Labeled.Rule) (actor : Name) (before after : Source) : Prop :=
  (rule = .iter ∨ rule = .finish ∨ rule = .divert ∧ (savedWord before actor).length < (savedWord after actor).length) →
    ∀ row code stack view, before actor = some row → row.phase = .reloading code stack view →
      (Cordis.SemanticHead.evaluate model.program actor (model.draw before) code before).isSome

private theorem partial_landing {model : Cordis.PaperTotal.Model Name Key Value Code Error}
    {actor : Name} {code : Code} {before after : Source} {token : SourceUndo} {next : Option Code}
    (total : Cordis.PaperTotal.Landing model.program model.draw model.failed actor code before after token next)
    (success : (Cordis.SemanticHead.evaluate model.program actor (model.draw before) code before).isSome) :
    Cordis.Stages.Land model.program actor code before after token next := by
  rcases Cordis.PaperTotal.landing_cases model.program model.draw model.failed total with actual | ⟨failed, _⟩
  · exact actual.1
  · rw [failed] at success
    cases success

theorem native_of_total {model : Cordis.PaperTotal.Model Name Key Value Code Error}
    {rule : Cordis.Labeled.Rule} {actor : Name} {before after : Source}
    (step : Cordis.PaperTotal.Labeled.Step model rule actor before after)
    (success : CommittedHeadsSucceed model rule actor before after) : Cordis.Labeled.Step model.program rule actor before after := by
  cases step with
  | insert before actor entry parent ready => exact .insert _ _ _ _ ready
  | retire before actor present => exact .retire _ _ present
  | remove before actor ready => exact .remove _ _ ready
  | begin before actor row view present inactive clean target => exact .begin _ _ _ _ present inactive clean target
  | iter before middle actor row code stack view token next present loading target total =>
    exact .iter _ _ _ _ _ _ _ _ _ present loading target
      (partial_landing total (success (.inl rfl) row code stack view present loading))
  | finish before middle actor row code stack view token present loading target total =>
    exact .finish _ _ _ _ _ _ _ _ present loading target
      (partial_landing total (success (.inr (.inl rfl)) row code stack view present loading))
  | divert before middle actor row code stack view tail present loading stale alternative =>
    refine .divert _ _ _ _ _ _ _ _ present loading stale ?_
    rcases alternative with abort | ⟨token, next, total, rfl⟩
    · exact .inl abort
    · obtain ⟨localProgram, structural⟩ := Cordis.PaperTotal.landing_structural model.program model.draw model.failed total
      obtain ⟨middleRow, middlePresent, _, _⟩ := Cordis.Ordering.land_existing_control localProgram structural _ row present
      have pushed := Cordis.Calculus.mark_self middle _ middleRow (.unloading (token :: stack) view) middlePresent
      have longer : (savedWord before actor).length <
          (savedWord (Cordis.Calculus.mark middle actor (.unloading (token :: stack) view)) actor).length := by
        simp [savedWord, pushed, present, loading, Cordis.Calculus.Phase.accumulator]
      exact .inr ⟨token, next, partial_landing total (success (.inr (.inr ⟨rfl, longer⟩)) row code stack view present loading), rfl⟩
  | leave before actor row stack view present active stale => exact .leave _ _ _ _ _ present active stale
  | unload before actor row stack view present unloading free => exact .unload _ _ _ _ _ present unloading free

/-- Assemble the guarded paper history from accepted cuts. The induction
establishes saved-word agreement before each step uses it. In particular
an unload uses its guarded endpoint directly. -/
theorem guarded_of_accepted_cuts {last : Nat} {source : SourceProgram} (paper : PaperProgram)
    (agrees : ProgramAgreement source paper)
    (state : Nat → Source) (rule : Nat → Cordis.Labeled.Rule) (actor : Nat → Name)
    (initial : state 0 = fun _ => none)
    (rootOnly : ∀ cut, cut < last → rule cut = .insert →
      ∀ row, state (cut + 1) (actor cut) = some row → row.parent = none)
    (native : ∀ cut, cut < last → rule cut ≠ .unload →
      Cordis.Labeled.Step source (rule cut) (actor cut) (state cut) (state (cut + 1)))
    (cleanup : ∀ cut, cut < last → rule cut = .unload →
      let notes := Vestigial.cutNotes (registry ∘ state) actor cut
      GuardedSuffix.SavedWordsAgree (registry (state cut)) notes →
      GuardedSuffix.Unload (actor cut) (registry (state cut)) notes (registry (state (cut + 1)))) :
    ∃ guarded : GuardedHistory.Trace paper last,
      (∀ cut, guarded.state cut = registry (state cut) ∧
        guarded.notes cut = Vestigial.cutNotes (registry ∘ state) actor cut) ∧
      (∀ cut, cut < last → guarded.rule cut = ruleLabel (rule cut) ∧ guarded.actor cut = actor cut) := by
  let events (cut : Nat) := eventAt (rule cut) (actor cut) (state (cut + 1))
  have transition (cut : Nat) (bounded : cut < last)
      (recorded : GuardedSuffix.SavedWordsAgree (registry (state cut))
        (Vestigial.cutNotes (registry ∘ state) actor cut)) :
      eventRule (events cut) = ruleLabel (rule cut) ∧ Vestigial.eventActor (events cut) = actor cut ∧
      GuardedSuffix.Transition paper (Vestigial.cutNotes (registry ∘ state) actor cut)
        (events cut) (registry (state cut)) (registry (state (cut + 1))) := by
    by_cases unloading : rule cut = .unload
    · simp only [events, unloading, eventAt]
      exact ⟨rfl, rfl, cleanup cut bounded unloading recorded⟩
    · exact transition_of_native_step agrees (native cut bounded unloading) _
        (rootOnly cut bounded) recorded (fun impossible => False.elim (unloading impossible))
  have next (cut : Nat) (bounded : cut < last)
      (recorded : GuardedSuffix.SavedWordsAgree (registry (state cut))
        (Vestigial.cutNotes (registry ∘ state) actor cut)) :
      GuardedSuffix.Step paper (events cut) (cut + 1) (registry (state cut))
        (Vestigial.cutNotes (registry ∘ state) actor cut) (registry (state (cut + 1)))
        (Vestigial.cutNotes (registry ∘ state) actor (cut + 1)) := by
    obtain ⟨_, acting, took⟩ := transition cut bounded recorded
    refine ⟨took, ?_⟩
    change Vestigial.cutNotes (registry ∘ state) actor (cut + 1) =
      Vestigial.noteStep _ _ (Vestigial.eventActor (events cut)) _ _
    rw [acting]
    rfl
  have empty : registry (state 0) = fun _ => none := by simp [initial]
  have seed : Vestigial.cutNotes (registry ∘ state) actor 0 = (fun _ => none, fun _ => []) := by
    unfold Vestigial.cutNotes
    congr
    funext name
    exact congrArg (fun state : Paper => state name |>.map (fun _ => 0)) empty
  have recorded (cut : Nat) (bounded : cut ≤ last) :
      GuardedSuffix.SavedWordsAgree (registry (state cut))
        (Vestigial.cutNotes (registry ∘ state) actor cut) := by
    induction cut with
    | zero => intro name; rw [empty, seed]; rfl
    | succ cut ih =>
      exact GuardedSuffix.step_projects (next cut (by omega) (ih (by omega))) (ih (by omega))
  refine ⟨⟨registry ∘ state, Vestigial.cutNotes (registry ∘ state) actor, events, empty, seed,
    fun cut bounded => next cut bounded (recorded cut (by omega))⟩, fun _ => ⟨rfl, rfl⟩, ?_⟩
  intro cut bounded
  have labels := transition cut bounded (recorded cut (by omega))
  exact ⟨labels.1, labels.2.1⟩

variable {model : Cordis.PaperTotal.Model Name Key Value Code Error} {last : Nat}

local notation "IndexedSource" => Cordis.PaperTotal.Trace model (fun _ => none) last

def sourceNotes (trace : IndexedSource) (cut : Nat) : Notes :=
  Vestigial.cutNotes (registry ∘ trace.state) trace.actor cut

/-- The indexed implementation model supplies the companion's actual
guarded trace once the reached primitive and cleanup interpretations
agree. Every stamp is computed at the same accepted rule index. -/
theorem guarded_of_indexed (trace : IndexedSource) (paper : PaperProgram)
    (agrees : ProgramAgreement model.program paper)
    (rootOnly : ∀ cut, cut < last → trace.rule cut = .insert →
      ∀ row, trace.state (cut + 1) (trace.actor cut) = some row → row.parent = none)
    (success : ∀ cut, cut < last → CommittedHeadsSucceed model (trace.rule cut) (trace.actor cut)
      (trace.state cut) (trace.state (cut + 1)))
    (cleanup : ∀ cut, cut < last → trace.rule cut = .unload →
      GuardedSuffix.SavedWordsAgree (registry (trace.state cut)) (sourceNotes trace cut) →
      CleanupAgreement (trace.state cut) (trace.actor cut) (sourceNotes trace cut)) :
    ∃ guarded : GuardedHistory.Trace paper last,
      (∀ cut, guarded.state cut = registry (trace.state cut) ∧ guarded.notes cut = sourceNotes trace cut) ∧
      (∀ cut, cut < last → guarded.rule cut = ruleLabel (trace.rule cut) ∧ guarded.actor cut = trace.actor cut) := by
  have native (cut : Nat) (bounded : cut < last) :=
    native_of_total (trace.step cut bounded) (success cut bounded)
  apply guarded_of_accepted_cuts paper agrees trace.state trace.rule trace.actor trace.start rootOnly
  · exact fun cut bounded _ => native cut bounded
  · intro cut bounded unloading
    dsimp only
    intro recorded
    have taken := (transition_of_native_step agrees (native cut bounded) (sourceNotes trace cut)
      (rootOnly cut bounded) recorded (fun _ => cleanup cut bounded unloading recorded)).2.2
    simpa only [unloading, eventAt, GuardedSuffix.Transition] using taken

/-- At a represented implementation cut, the paper's observational square
uses the accepted actor and rule, the projected source registry, and the
saved words from the indexed commits. The result concerns the completed
paper maps on rollback probes. -/
theorem indexed_entangled_table_square (trace : IndexedSource) {paper : PaperProgram}
    (meaning : PaperCordis.PartialReplayRegistry.Coeffects paper)
    (guarded : GuardedHistory.Trace paper last) {cut : Nat} (bounded : cut < last)
    (state : guarded.state cut = registry (trace.state cut))
    (notes : guarded.notes cut = sourceNotes trace cut)
    (rule : guarded.rule cut = ruleLabel (trace.rule cut))
    (selectedActor : guarded.actor cut = trace.actor cut)
    (actor : Name) (row foreign : SourceFiber)
    (present : trace.state cut actor = some row)
    (foreignPresent : trace.state cut (trace.actor cut) = some foreign)
    (different : trace.actor cut ≠ actor)
    (separate : ¬ PaperCordis.EntangledApplications.ProviderOverlap (fiber row) (fiber foreign)) :
    let before := registry (trace.state cut)
    let recorded := sourceNotes trace cut
    let other := trace.actor cut
    let rollback := PaperCordis.Repairs.IncarnationReplay.replay recorded.1 (recorded.2 actor)
    ∃ use middle nativeMiddle native,
      PaperCordis.Repairs.GuardedPartialApplications.Application meaning recorded other use before middle ∧
      PaperCordis.EntangledApplications.FrozenApplication paper other use before nativeMiddle native ∧
      use.allowed (ruleLabel (trace.rule cut)) before other ∧
      let revise := PaperCordis.Repairs.EntangledCleanupBoundary.completedRevision
        use recorded.1 (recorded.2 other) native
      PaperCordis.RuleEvaluation.TablesUnchanged (revise before) middle ∧
      ∀ owner key, PaperCordis.Iterators.OptionRel (meaning.observe key).r
        (PaperCordis.StageRecovery.tableAt (rollback (revise before)) owner key)
        (PaperCordis.StageRecovery.tableAt (revise (rollback before)) owner key) := by
  have rowPresent : guarded.state cut actor = some (fiber row) := by simp [state, present]
  have otherPresent : guarded.state cut (guarded.actor cut) = some (fiber foreign) := by
    simp [state, selectedActor, foreignPresent]
  have distinct : guarded.actor cut ≠ actor := by simpa only [selectedActor] using different
  have square := PaperCordis.Repairs.EntangledCleanupBoundary.guarded_clause_two
    guarded meaning bounded actor (fiber row) (fiber foreign) rowPresent otherPresent distinct separate
  simpa only [state, notes, rule, selectedActor] using square

end Rules

section CheckedHistory
open PaperCordis.Repairs
open Cordis.CoreRegistrySource (Atom Datum)
open Cordis.PaperHostTrace (Snapshot)
open Cordis.PaperLiveRegistry (Callbacks decode Represents)
open Cordis.PaperLiveTrace (Ordinary ProjectedHistory RecordedStep UnloadCommitsAdmitted)

variable {α World : Type} [DecidableEq α]
local notation "A" => Atom α
local notation "D" => Datum α
local notation "Model" => Cordis.PaperTotal.Model A A D D D
local notation "Indexed" => Cordis.PaperTotal.Trace
local notation "Live" => Cordis.PaperLiveHistory.History
local notation "LivePaperProgram" => D → PaperCordis.Stages.Instruction A A D D D

omit [DecidableEq α] in
/-- At the executable inverse boundary, a captured identity representing
one birth matches precisely the corresponding live birth. The interpretation
is local to the named child and requires distinct identities for its births. -/
theorem source_retirement_test {host : Cordis.PaperInverseExecution.Host α World}
    {encode : Nat → D} (injective : ∀ a b, encode a = encode b → a = b)
    (truthy : ∀ birth, (encode birth).truthy = true)
    (compares : ∀ stamp (current : Option Nat),
      host.identical (encode stamp) ((current.map encode).getD (.scalar .nil)) = true ↔
        current.map encode = some (encode stamp))
    {stamp : Nat} {current : Option Nat} :
    ((encode stamp).truthy && host.identical (encode stamp) ((current.map encode).getD (.scalar .nil))) =
      decide (current = some stamp) := by
  have matching : (current.map encode = some (encode stamp)) ↔ current = some stamp := by
    constructor
    · cases current with
      | none => simp
      | some birth =>
        intro same
        exact congrArg some (injective birth stamp (Option.some.inj same))
    · intro same
      rw [same]
      rfl
  rw [truthy, Bool.true_and]
  by_cases atBirth : current = some stamp
  · rw [(compares _ _).mpr (matching.mpr atBirth)]
    simp [atBirth]
  · have misses : host.identical (encode stamp) ((current.map encode).getD (.scalar .nil)) ≠ true :=
      fun found => atBirth (matching.mp ((compares _ _).mp found))
    rw [Bool.eq_false_iff.mpr misses]
    simp [atBirth]

/-- The Clojure-source inverse emits the same retirement patch as the paper
birth test when the source field and capture encode those births. A later
incarnation at the same name leaves the accumulated edits and world intact. -/
theorem source_retire_at_birth (host : Cordis.PaperInverseExecution.Host α World)
    (fibers edits : Cordis.RealmSource.Rows α) (name : A) (world : World)
    (encode : Nat → D) (stamp : Nat) (current : Option Nat)
    (identity : Cordis.PaperInverseExecution.rowField fibers name (.keyword ":identity") =
      current.map encode)
    (injective : ∀ a b, encode a = encode b → a = b)
    (truthy : ∀ birth, (encode birth).truthy = true)
    (compares : ∀ saved (live : Option Nat),
      host.identical (encode saved) ((live.map encode).getD (.scalar .nil)) = true ↔
        live.map encode = some (encode saved)) :
    Cordis.PaperInverseExecution.inverse host fibers edits (.retire name (encode stamp)) world =
      some (.ok (if current = some stamp then
        Cordis.PaperInverseExecution.patchField edits name (.keyword ":retired") (.scalar (.boolean true))
        else edits), world) := by
  rw [Cordis.PaperInverseExecution.inverse_retire, identity]
  rw [source_retirement_test (host := host) injective truthy compares]
  by_cases h : current = some stamp <;> simp [h]

/-- The actual child overlay installs its identity field. Applying a saved
retirement from a distinct birth at that name leaves the edits untouched. -/
theorem source_retire_after_reuse (host : Cordis.PaperInverseExecution.Host α World)
    (callbacks : Callbacks α) (rows edits : Cordis.RealmSource.Rows α) (actor child : A) (world : World)
    (declaration : Cordis.PaperInsertionCorrespondence.Declaration α)
    (parent : actor ≠ .nil) (absent : Cordis.PaperInverseExecution.findRow rows child = none)
    (represented : Represents callbacks rows)
    (encode : Nat → D) (saved live : Nat) (later : saved ≠ live)
    (injective : ∀ a b, encode a = encode b → a = b)
    (truthy : ∀ birth, (encode birth).truthy = true)
    (compares : ∀ stamp (current : Option Nat),
      host.identical (encode stamp) ((current.map encode).getD (.scalar .nil)) = true ↔
        current.map encode = some (encode stamp)) :
    let changed := (Cordis.PaperIterationExecution.childEdit actor child declaration (encode live)).edits.foldl
      Cordis.RealmSource.writeRow rows
    Cordis.PaperInverseExecution.inverse host changed edits (.retire child (encode saved)) world =
      some (.ok edits, world) := by
  dsimp only
  have installed := (Cordis.PaperLiveChild.child_overlay callbacks rows actor child declaration
    (encode live) parent absent represented).2.2
  rw [source_retire_at_birth host _ edits child world encode saved (some live) installed
    injective truthy compares, if_neg (fun same => later (Option.some.inj same).symm)]

open Cordis.PaperInverseExecution (Token inverse_retire runStack UnloadResult)
open Cordis.PaperLiveUnload (ReachedInverseCallbacks)

local notation "sourceRun" => runStack Cordis.RealmSourceInputs.core
  Cordis.PaperStageSyntax.source_inverse Cordis.PaperStageSyntax.source_write_binding

/-- A successful unload can omit any inverses that leave its edit overlay
and callback world unchanged. Its remaining calls retain their reached
callback interpretation. The result is stated for successful cleanup
because a failure records the unprocessed raw stack. -/
private theorem filter_inert_inverses (host : Cordis.PaperInverseExecution.Host α World)
    (callbacks : Callbacks α) (rows : Cordis.RealmSource.Rows α) (actor : A)
    (keep : Token α → Bool) (stack : List (Token α))
    (inert : ∀ token ∈ stack, keep token = false → ∀ edits world,
      Cordis.PaperInverseExecution.inverse host rows edits token world = some (.ok edits, world))
    (edits : Cordis.RealmSource.Rows α) (world after : World) (landed : UnloadResult α)
    (ran : sourceRun host rows actor stack edits world = some (landed, after))
    (ordinary : landed.error = none)
    (denotes : ReachedInverseCallbacks host callbacks rows stack edits world) :
    sourceRun host rows actor (stack.filter keep) edits world = some (landed, after) ∧
      ReachedInverseCallbacks host callbacks rows (stack.filter keep) edits world := by
  induction stack generalizing edits world with
  | nil => exact ⟨ran, trivial⟩
  | cons token rest ih =>
    have tailInert := fun next member => inert next (List.mem_cons_of_mem _ member)
    cases kept : keep token with
    | false =>
      have unchanged := inert token List.mem_cons_self kept edits world
      unfold Cordis.PaperInverseExecution.inverse at unchanged
      have suffix : sourceRun host rows actor rest edits world = some (landed, after) := by
        simpa only [runStack, unchanged, Option.bind_some] using ran
      have tailDenotes := (denotes edits world (inert token List.mem_cons_self kept edits world)).2
      simpa only [List.filter_cons, kept, Bool.false_eq_true, if_false] using
        ih tailInert edits world suffix tailDenotes
    | true =>
      simp only [List.filter_cons, kept, if_true]
      cases applied : Cordis.PaperInverseExecution.inverse host rows edits token world with
      | none =>
        unfold Cordis.PaperInverseExecution.inverse at applied
        simp only [runStack, applied] at ran
        cases ran
      | some result =>
        rcases result with ⟨outcome, nextWorld⟩
        cases outcome with
        | error error =>
          unfold Cordis.PaperInverseExecution.inverse at applied
          simp only [runStack, applied] at ran
          cases ran
          cases ordinary
        | ok changed =>
          have reached := denotes changed nextWorld applied
          unfold Cordis.PaperInverseExecution.inverse at applied
          have suffix : sourceRun host rows actor rest changed nextWorld = some (landed, after) := by
            simpa only [runStack, applied, Option.bind_some] using ran
          obtain ⟨filtered, interpreted⟩ := ih tailInert changed nextWorld suffix reached.2
          refine ⟨?_, ?_⟩
          · simpa only [runStack, applied, Option.bind_some] using filtered
          · intro output final previous
            have same := Option.some.inj ((show Cordis.PaperInverseExecution.inverse host rows edits token world =
              some (.ok changed, nextWorld) from applied).symm.trans previous)
            cases same
            exact ⟨reached.1, interpreted⟩

def keepSourceInverse (host : Cordis.PaperInverseExecution.Host α World)
    (rows : Cordis.RealmSource.Rows α) : Token α → Bool
  | .retire child identity => identity.truthy && host.identical identity
      ((Cordis.PaperInverseExecution.rowField rows child (.keyword ":identity")).getD (.scalar .nil))
  | _ => true

/-- Only child births carry runtime allocation tokens. A root reissued at a
child's old name can therefore have a live birth stamp and no identity field. -/
theorem source_retire_with_tokenless_births (host : Cordis.PaperInverseExecution.Host α World)
    (rows : Cordis.RealmSource.Rows α) (child : A)
    (identityAt : Nat → Option D) (live : Option Nat) (stamp : Nat) (captured : D)
    (origin : identityAt stamp = some captured)
    (current : Cordis.PaperInverseExecution.rowField rows child (.keyword ":identity") =
      live.bind identityAt)
    (unique : ∀ first second token, identityAt first = some token →
      identityAt second = some token → first = second)
    (truthy : captured.truthy = true)
    (compares : host.identical captured ((live.bind identityAt).getD (.scalar .nil)) = true ↔
      live.bind identityAt = some captured) :
    keepSourceInverse host rows (.retire child captured) = decide (live = some stamp) ∧
      (keepSourceInverse host rows (.retire child captured) = true →
        (Cordis.PaperInverseExecution.findRow rows child).isSome = true) := by
  have bound : live.bind identityAt = some captured ↔ live = some stamp := by
    constructor
    · intro found
      obtain ⟨birth, atBirth, same⟩ := Option.bind_eq_some_iff.mp found
      exact atBirth.trans (congrArg some (unique _ _ captured same origin))
    · rintro rfl
      exact origin
  have guardAgreement : keepSourceInverse host rows (.retire child captured) = true ↔
      live = some stamp := by
    change (captured.truthy && host.identical captured
      ((Cordis.PaperInverseExecution.rowField rows child (.keyword ":identity")).getD (.scalar .nil))) =
      true ↔ _
    rw [truthy, Bool.true_and, current]
    exact compares.trans bound
  refine ⟨?_, ?_⟩
  · by_cases same : live = some stamp
    · rw [guardAgreement.mpr same]
      simp [same]
    · rw [Bool.eq_false_iff.mpr (fun yes => same (guardAgreement.mp yes))]
      simp [same]
  · intro selected
    have field : Cordis.PaperInverseExecution.rowField rows child (.keyword ":identity") = some captured :=
      current.trans (bound.mpr (guardAgreement.mp selected))
    cases found : Cordis.PaperInverseExecution.findRow rows child with
    | none => simp [Cordis.PaperInverseExecution.rowField, found] at field
    | some => rfl

/-- The raw successful unload is interpreted by discharging the inverses
whose runtime guards allow them to act. A retirement rejected by the
identity test is omitted even if the raw name currently has a live row. -/
theorem source_unload_guarded (host : Cordis.PaperInverseExecution.Host α World)
    (callbacks : Callbacks α) (rows : Cordis.RealmSource.Rows α) (actor : A)
    (stack : List (Token α)) (world after : World) (landed : UnloadResult α)
    (represented : Represents callbacks rows)
    (denotes : ReachedInverseCallbacks host callbacks rows stack [] world)
    (liveTarget : ∀ child identity, Token.retire child identity ∈ stack →
      (identity.truthy && host.identical identity
        ((Cordis.PaperInverseExecution.rowField rows child (.keyword ":identity")).getD (.scalar .nil))) = true →
      (Cordis.PaperInverseExecution.findRow rows child).isSome = true)
    (ran : Cordis.PaperInverseExecution.unload host rows actor stack (.scalar .nil) world = some (landed, after))
    (ordinary : landed.error = none) :
    let keep := keepSourceInverse host rows
    Represents callbacks (landed.edits.foldl Cordis.RealmSource.writeRow rows) ∧
      decode callbacks (landed.edits.foldl Cordis.RealmSource.writeRow rows) =
        Cordis.Calculus.discharge Cordis.Stages.undo
          ((stack.filter keep).map (Cordis.PaperLiveRegistry.inverse callbacks)) (decode callbacks rows) := by
  intro keep
  have inert : ∀ token ∈ stack, keep token = false → ∀ edits atWorld,
      Cordis.PaperInverseExecution.inverse host rows edits token atWorld = some (.ok edits, atWorld) := by
    intro token _ dropped edits atWorld
    cases token with
    | operate | restrict => cases dropped
    | retire child identity =>
      change (identity.truthy && host.identical identity
        ((Cordis.PaperInverseExecution.rowField rows child (.keyword ":identity")).getD (.scalar .nil))) =
        false at dropped
      rw [inverse_retire, dropped]
      rfl
  obtain ⟨filtered, interpreted⟩ := filter_inert_inverses host callbacks rows actor keep stack inert
    [] world after landed ran ordinary denotes
  apply Cordis.PaperLiveUnload.unload_structural_on host callbacks rows actor _ world after landed
    represented interpreted _ filtered ordinary
  intro child identity member
  obtain ⟨raw, matched⟩ := List.mem_filter.mp member
  exact ⟨fun _ => liveTarget child identity raw matched, fun _ _ _ => matched⟩

local notation "BirthCapture" => IncarnationReplay.Capture A A D

def keepBirth (live : A → Option Nat) (capture : BirthCapture) : Bool :=
  match capture.token with
  | .retire child => decide (live child = some capture.index)
  | _ => true

/-- The raw accumulator erases Unit occurrences. Filtering annotations
keeps every surviving token together with its original birth stamp. -/
def withoutUnits (captures : List BirthCapture) : List BirthCapture :=
  captures.filter fun capture => match capture.token with
    | .unit => false
    | _ => true

private def sourceInverse : PaperCordis.Stages.Inverse A A D → Cordis.Stages.Inverse A A D
  | .unit => .unit
  | .retire name => .retire name
  | .restrict owner key => .restrict owner key
  | .operate owner key value => .operate owner key value

omit [DecidableEq α] in
private theorem inverse_sourceInverse (token : PaperCordis.Stages.Inverse A A D) :
    inverse (sourceInverse token) = token := by cases token <;> rfl

/-- The full logical word and its raw representative replay on the same
bindings and retirement targets. The normalization removes only Unit
occurrences and leaves the surviving birth stamps untouched. -/
private theorem lifted_replay (full : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (live : A → Option Nat) (word : List BirthCapture) :
    ∃ next,
      registry next = IncarnationReplay.replay live word (registry full) ∧
      registry (Cordis.PaperAccumulator.normalize next) =
        IncarnationReplay.replay live (withoutUnits word) (registry (Cordis.PaperAccumulator.normalize full)) := by
  induction word generalizing full with
  | nil => exact ⟨full, rfl, rfl⟩
  | cons capture rest prior =>
    have applyUndo (state : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D) :=
      registry_undo (sourceInverse capture.token) state
    simp only [inverse_sourceInverse] at applyUndo
    cases token : capture.token with
    | unit =>
      simpa only [withoutUnits, List.filter_cons, token, Bool.false_eq_true, if_false,
        IncarnationReplay.replay, IncarnationReplay.Capture.apply, PaperCordis.Stages.undo] using prior full
    | restrict | operate =>
      obtain ⟨next, native, normalized⟩ := prior (Cordis.Stages.undo (sourceInverse capture.token) full)
      refine ⟨next, ?_, ?_⟩
      · rw [native, applyUndo full]
        simp only [IncarnationReplay.replay, IncarnationReplay.Capture.apply, token]
      · rw [normalized, Cordis.PaperAccumulator.normalize_undo, applyUndo]
        simp only [withoutUnits, List.filter_cons, token, if_true, IncarnationReplay.replay,
          IncarnationReplay.Capture.apply]
    | retire child =>
      by_cases atBirth : live child = some capture.index
      · obtain ⟨next, native, normalized⟩ := prior (Cordis.Stages.undo (sourceInverse capture.token) full)
        refine ⟨next, ?_, ?_⟩
        · rw [native, applyUndo full]
          simp only [IncarnationReplay.replay, IncarnationReplay.Capture.apply, token, if_pos atBirth,
            PaperCordis.Stages.undo]
        · rw [normalized, Cordis.PaperAccumulator.normalize_undo, applyUndo]
          simp only [withoutUnits, List.filter_cons, token, if_true, IncarnationReplay.replay,
            IncarnationReplay.Capture.apply, if_pos atBirth, PaperCordis.Stages.undo]
      · simpa only [withoutUnits, List.filter_cons, token, if_true, IncarnationReplay.replay,
          IncarnationReplay.Capture.apply, if_neg atBirth] using prior full

omit [DecidableEq α] in
/-- Removing Unit from the annotated word matches the implementation's
normalized saved word at every row. -/
theorem normalized_saved_words_agree
    (full : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (notes : Vestigial.CutNotes A A D)
    (recorded : GuardedSuffix.SavedWordsAgree (registry full) notes) :
    GuardedSuffix.SavedWordsAgree (registry (Cordis.PaperAccumulator.normalize full))
      (notes.1, fun name => withoutUnits (notes.2 name)) := by
  let keep : PaperCordis.Stages.Inverse A A D → Bool := fun token =>
    match token with | .unit => false | _ => true
  have captured (word : List BirthCapture) :
      (withoutUnits word).map IncarnationReplay.Capture.token =
        (word.map IncarnationReplay.Capture.token).filter keep := by
    induction word with
    | nil => rfl
    | cons head tail ih =>
      cases token : head.token <;> simp [withoutUnits, token, keep, ← ih]
  have native (word : List (Cordis.Stages.Inverse A A D)) :
      (Cordis.PaperAccumulator.word word).map inverse = (word.map inverse).filter keep := by
    induction word with
    | nil => rfl
    | cons head tail ih =>
      cases head <;> simp [Cordis.PaperAccumulator.word, inverse, keep, ← ih]
  intro name
  change (withoutUnits (notes.2 name)).map IncarnationReplay.Capture.token =
    PaperCordis.PartialReplayRegistry.saved (registry (Cordis.PaperAccumulator.normalize full)) name
  rw [captured, recorded name]
  cases found : full name with
  | none => simp [PaperCordis.PartialReplayRegistry.saved, Cordis.PaperAccumulator.normalize, found]
  | some row =>
    cases phaseAt : row.phase <;> simp [PaperCordis.PartialReplayRegistry.saved, Cordis.PaperAccumulator.normalize,
      found, fiber, phase, Cordis.PaperAccumulator.fiber, Cordis.PaperAccumulator.phase, phaseAt,
      PaperCordis.Calculus.Phase.accumulator, native]

/-- A guarded unload on a decoded implementation cut lifts to the logical
cut with all Unit occurrences, preserving the two projected endpoints. -/
theorem lift_normalized_unload
    (full : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (actor : A) (notes : Vestigial.CutNotes A A D)
    (visibleAfter : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D)
    (recorded : GuardedSuffix.SavedWordsAgree (registry full) notes)
    (taken : GuardedSuffix.Unload actor (registry (Cordis.PaperAccumulator.normalize full))
      (notes.1, fun name => withoutUnits (notes.2 name)) visibleAfter) :
    ∃ next, GuardedSuffix.Unload actor (registry full) notes (registry next) ∧
      registry (Cordis.PaperAccumulator.normalize next) = visibleAfter := by
  obtain ⟨visible, view, atVisible, unloading, noUses, endpoint⟩ := taken
  obtain ⟨original, atActor⟩ : ∃ row, full actor = some row := by
    cases found : full actor with
    | none => simp [Cordis.PaperAccumulator.normalize, found] at atVisible
    | some row => exact ⟨row, rfl⟩
  have rowEq : fiber (Cordis.PaperAccumulator.fiber original) = visible := by
    simpa [Cordis.PaperAccumulator.normalize, atActor] using atVisible
  have fullPhase : (fiber original).phase = .unloading ((notes.2 actor).map IncarnationReplay.Capture.token) view := by
    rw [← rowEq] at unloading
    have saved := recorded actor
    have present : registry full actor = some (fiber original) := by simp [atActor]
    rw [PaperCordis.PartialReplayRegistry.saved, present] at saved
    cases phaseAt : original.phase <;>
      simp [fiber, phase, Cordis.PaperAccumulator.fiber, Cordis.PaperAccumulator.phase, phaseAt] at unloading saved ⊢
    exact ⟨saved.symm, unloading.2⟩
  have free : ¬ PaperCordis.Calculus.Relied (registry full) actor :=
    fun used => noUses ((relied_iff _ _).mpr ((Cordis.PaperAccumulator.relied _ _).mpr ((relied_iff _ _).mp used)))
  obtain ⟨replayed, fullReplay, visibleReplay⟩ := lifted_replay full notes.1 (notes.2 actor)
  refine ⟨Cordis.Calculus.mark replayed actor .inactive,
    ⟨fiber original, view, by simp [atActor], fullPhase, free, ?_⟩, ?_⟩
  · rw [registry_mark, fullReplay]
    rfl
  · rw [Cordis.PaperAccumulator.normalize_mark, registry_mark, visibleReplay, endpoint]
    rfl

/-- Allocation records for the saved occurrences and the live identity
fields supply both runtime guard obligations for the whole unload word. -/
theorem source_stack_birth_guards (host : Cordis.PaperInverseExecution.Host α World)
    (callbacks : Callbacks α) (rows : Cordis.RealmSource.Rows α)
    (paired : List (Token α × BirthCapture)) (live : A → Option Nat)
    (identityAt : A → Nat → Option D)
    (tokens : ∀ pair ∈ paired, inverse (Cordis.PaperLiveRegistry.inverse callbacks pair.1) = pair.2.token)
    (origin : ∀ pair ∈ paired, ∀ child token, pair.1 = .retire child token →
      identityAt child pair.2.index = some token ∧ token.truthy = true)
    (current : ∀ child, Cordis.PaperInverseExecution.rowField rows child (.keyword ":identity") =
      (live child).bind (identityAt child))
    (unique : ∀ child first second token, identityAt child first = some token →
      identityAt child second = some token → first = second)
    (compares : ∀ child token, token.truthy = true → (host.identical token
      (((live child).bind (identityAt child)).getD (.scalar .nil)) = true ↔
      (live child).bind (identityAt child) = some token)) :
    (∀ child token, Token.retire child token ∈ paired.map Prod.fst →
      keepSourceInverse host rows (.retire child token) = true →
      (Cordis.PaperInverseExecution.findRow rows child).isSome = true) ∧
    ∀ pair ∈ paired, keepSourceInverse host rows pair.1 = keepBirth live pair.2 := by
  have retirePair (pair : Token α × BirthCapture) (member : pair ∈ paired) (child : A) (token : D)
      (raw : pair.1 = .retire child token) :=
    source_retire_with_tokenless_births host rows child (identityAt child) (live child)
      pair.2.index token (origin pair member child token raw).1 (current child) (unique child)
      (origin pair member child token raw).2 (compares child token (origin pair member child token raw).2)
  refine ⟨?_, ?_⟩
  · intro child token stored
    obtain ⟨pair, member, raw⟩ := List.mem_map.mp stored
    exact (retirePair pair member child token raw).2
  · intro pair member
    have projected := tokens pair member
    cases raw : pair.1 with
    | restrict | operate =>
      simp only [keepBirth, ← projected, raw]
      rfl
    | retire child token =>
      rw [(retirePair pair member child token raw).1]
      simp only [keepBirth, ← projected, raw]
      rfl

private theorem replay_filtered (live : A → Option Nat) (word : List BirthCapture)
    (state : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D) :
    PaperCordis.Calculus.discharge PaperCordis.Stages.undo
      ((word.filter (keepBirth live)).map IncarnationReplay.Capture.token) state =
      IncarnationReplay.replay live word state := by
  induction word generalizing state with
  | nil => rfl
  | cons capture rest ih =>
    cases token : capture.token with
    | unit | restrict | operate =>
      simpa only [List.filter_cons, keepBirth, token, if_true, List.map_cons,
        PaperCordis.Calculus.discharge, IncarnationReplay.replay, IncarnationReplay.Capture.apply] using
        ih (PaperCordis.Stages.undo capture.token state)
    | retire child =>
      by_cases atBirth : live child = some capture.index
      · simpa only [List.filter_cons, keepBirth, token, atBirth, decide_true, if_true, List.map_cons,
          PaperCordis.Calculus.discharge, IncarnationReplay.replay, IncarnationReplay.Capture.apply,
          PaperCordis.Stages.undo] using ih (PaperCordis.Calculus.retire state child)
      · simpa only [List.filter_cons, keepBirth, token, atBirth, decide_false, Bool.false_eq_true, if_false,
          IncarnationReplay.replay, IncarnationReplay.Capture.apply] using ih state

/-- A successful raw unload projects to birth-stamped replay as soon as
its raw tokens are paired with the corresponding stamped captures.
Matching is checked against the original live rows, even when the name
has already been reissued. -/
theorem source_unload_birth_replay (host : Cordis.PaperInverseExecution.Host α World)
    (callbacks : Callbacks α) (rows : Cordis.RealmSource.Rows α) (actor : A)
    (paired : List (Token α × BirthCapture)) (live : A → Option Nat)
    (world after : World) (landed : UnloadResult α)
    (represented : Represents callbacks rows)
    (denotes : ReachedInverseCallbacks host callbacks rows (paired.map Prod.fst) [] world)
    (liveTarget : ∀ child identity, Token.retire child identity ∈ paired.map Prod.fst →
      keepSourceInverse host rows (.retire child identity) = true →
      (Cordis.PaperInverseExecution.findRow rows child).isSome = true)
    (matching : ∀ pair ∈ paired,
      inverse (Cordis.PaperLiveRegistry.inverse callbacks pair.1) = pair.2.token ∧
      keepSourceInverse host rows pair.1 = keepBirth live pair.2)
    (ran : Cordis.PaperInverseExecution.unload host rows actor (paired.map Prod.fst)
      (.scalar .nil) world = some (landed, after))
    (ordinary : landed.error = none) :
    registry (decode callbacks (landed.edits.foldl Cordis.RealmSource.writeRow rows)) =
      IncarnationReplay.replay live (paired.map Prod.snd) (registry (decode callbacks rows)) := by
  have decoded := (source_unload_guarded host callbacks rows actor _ world after landed represented
    denotes liveTarget ran ordinary).2
  rw [decoded, registry_discharge, ← replay_filtered, List.map_map]
  have aligned : ∀ pairs : List (Token α × BirthCapture),
      (∀ pair ∈ pairs,
        inverse (Cordis.PaperLiveRegistry.inverse callbacks pair.1) = pair.2.token ∧
        keepSourceInverse host rows pair.1 = keepBirth live pair.2) →
      (((pairs.map Prod.fst).filter (keepSourceInverse host rows)).map
        (inverse ∘ Cordis.PaperLiveRegistry.inverse callbacks)) =
      (((pairs.map Prod.snd).filter (keepBirth live)).map IncarnationReplay.Capture.token) := by
    intro pairs
    induction pairs with
    | nil => intro _; rfl
    | cons pair rest ih =>
      intro all
      obtain ⟨token, guard⟩ := all pair List.mem_cons_self
      have tail := ih (fun entry member => all entry (List.mem_cons_of_mem _ member))
      simp only [List.map_cons, List.filter_cons, guard]
      cases keepBirth live pair.2 <;>
        simp only [Bool.false_eq_true, if_false, if_true, List.map_cons, Function.comp_apply, token, tail]
  rw [aligned paired matching]

omit [DecidableEq α] in
/-- The selected raw stack and stamped stack pair by position when their
token projections agree. This preserves multiplicity even when different
raw retirement tokens name the same child. -/
theorem pair_projected_stack (callbacks : Callbacks α) (stack : List (Token α)) (word : List BirthCapture)
    (projected : stack.map (inverse ∘ Cordis.PaperLiveRegistry.inverse callbacks) =
      word.map IncarnationReplay.Capture.token) :
    ∃ paired : List (Token α × BirthCapture), paired.map Prod.fst = stack ∧ paired.map Prod.snd = word ∧
      ∀ pair ∈ paired, inverse (Cordis.PaperLiveRegistry.inverse callbacks pair.1) = pair.2.token := by
  induction stack generalizing word with
  | nil =>
    cases word with
    | nil => exact ⟨[], rfl, rfl, by simp⟩
    | cons => cases projected
  | cons raw rest prior =>
    cases word with
    | nil => cases projected
    | cons stamped tail =>
      have head := (List.cons.inj projected).1
      obtain ⟨paired, first, second, aligned⟩ := prior tail (List.cons.inj projected).2
      refine ⟨(raw, stamped) :: paired, by simp [first], by simp [second], ?_⟩
      intro pair member
      rcases List.mem_cons.mp member with same | later
      · subst pair
        exact head
      · exact aligned pair later

/-- Callback agreement and allocation records for the actual prepared
unload word. The identity comparator is constrained at truthy tokens,
including when the live field is absent. -/
def GuardedUnloadOperands (host : Cordis.PaperStepExecution.Host α World) (fresh : D)
    (callbacks : Callbacks α) (before : Snapshot α World) (work : Cordis.PaperHostTrace.Pending α World)
    (notes : Vestigial.CutNotes A A D) : Prop :=
  ∀ stack,
    Cordis.PaperStepExecution.freeze work.source work.actor (.scalar .nil) fresh =
      some (.accumulate work.actor stack) →
    ReachedInverseCallbacks host.inverse callbacks before.rows stack [] work.world ∧
    ∀ paired : List (Token α × BirthCapture), paired.map Prod.fst = stack →
      paired.map Prod.snd = notes.2 work.actor →
      ∃ identityAt : A → Nat → Option D,
        (∀ pair ∈ paired, ∀ child token, pair.1 = .retire child token →
          identityAt child pair.2.index = some token ∧ token.truthy = true) ∧
        (∀ child, Cordis.PaperInverseExecution.rowField before.rows child (.keyword ":identity") =
          (notes.1 child).bind (identityAt child)) ∧
        (∀ child first second token, identityAt child first = some token →
          identityAt child second = some token → first = second) ∧
        ∀ child token, token.truthy = true → (host.inverse.identical token
          (((notes.1 child).bind (identityAt child)).getD (.scalar .nil)) = true ↔
          (notes.1 child).bind (identityAt child) = some token)

/-- A successful scheduled unload projects to an actual guarded lifecycle
transition, including the phase edit. The native preparation and commit
supply the selected raw stack and the unload guards at the live cut. -/
theorem scheduled_unload_birth_transition {host : Cordis.PaperStepExecution.Host α World}
    {fresh : D} {before : Snapshot α World}
    (callbacks : Callbacks α) (work : Cordis.PaperHostTrace.Pending α World)
    (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (result : Cordis.PaperCommitCorrespondence.Committed (Cordis.RealmSource.Rows α) D) (unloading : work.prepared.action = .unload)
    (ordinary : work.prepared.error = none)
    (sourceRep : Represents callbacks work.source) (liveRep : Represents callbacks before.rows)
    (unique : (work.source.map Prod.fst).Nodup)
    (names : ∀ pair ∈ work.source, pair.1 ≠ .nil)
    (notes : Vestigial.CutNotes A A D)
    (recorded : GuardedSuffix.SavedWordsAgree (registry (decode callbacks before.rows)) notes)
    (operands : GuardedUnloadOperands host fresh callbacks before work notes)
    (ran : Cordis.PaperStepExecution.commitPrepared before.rows work.actor work.prepared = some (some result)) :
    result.rule = .keyword ":L-Unload" ∧ result.error = none ∧ Represents callbacks result.state ∧
      GuardedSuffix.Unload work.actor (registry (decode callbacks before.rows)) notes
        (registry (decode callbacks result.state)) := by
  obtain ⟨phaseSelected, free⟩ := Cordis.PaperLiveUnloadGuard.scheduled_unload_guard callbacks
    work pending saved races unloading ordinary sourceRep unique names
  obtain ⟨raw, stack, found, captured, frozen⟩ := Cordis.PaperLiveReplay.unload_commit_stack
    saved races work pending unloading ordinary
  obtain ⟨_, row, view, present, phaseExact⟩ :=
    Cordis.PaperLiveReplay.unloading_phase callbacks before.rows work.actor raw stack found captured phaseSelected liveRep
  have word : (stack.map (inverse ∘ Cordis.PaperLiveRegistry.inverse callbacks)) =
      (notes.2 work.actor).map IncarnationReplay.Capture.token := by
    have recordedActor := recorded work.actor
    simpa [PaperCordis.PartialReplayRegistry.saved, present, fiber, phaseExact, phase,
      PaperCordis.Calculus.Phase.accumulator, List.map_map] using recordedActor.symm
  obtain ⟨paired, rawWord, stampedWord, tokens⟩ := pair_projected_stack callbacks stack _ word
  obtain ⟨denotes, records⟩ := operands stack frozen
  obtain ⟨identityAt, origin, current, uniqueBirth, compares⟩ := records paired rawWord stampedWord
  obtain ⟨liveTarget, guards⟩ :=
    source_stack_birth_guards host.inverse callbacks before.rows paired notes.1 identityAt
      tokens origin current uniqueBirth compares
  have matching pair (member : pair ∈ paired) :
      inverse (Cordis.PaperLiveRegistry.inverse callbacks pair.1) = pair.2.token ∧
      keepSourceInverse host.inverse before.rows pair.1 = keepBirth notes.1 pair.2 :=
    ⟨tokens pair member, guards pair member⟩
  have executed := Cordis.PaperLiveUnload.scheduled_unload_run work pending saved races ordinary stack frozen
  rw [← rawWord] at denotes executed
  obtain ⟨overlayRep, _⟩ := source_unload_guarded host.inverse callbacks before.rows work.actor _
    work.world before.world _ liveRep denotes liveTarget executed rfl
  have replayed := source_unload_birth_replay host.inverse callbacks before.rows work.actor paired notes.1
    work.world before.world _ liveRep denotes liveTarget matching executed rfl
  obtain ⟨label, clean, visible, endpoint⟩ := Cordis.PaperLiveUnloadControl.commit_mark callbacks
    before.rows work.actor work.prepared result unloading ordinary overlayRep ran
  refine ⟨label, clean, visible, fiber row, view, by simp [present], ?_, ?_, ?_⟩
  · simp only [fiber, phaseExact, phase, List.map_map, word]
  · exact fun used => free ((relied_iff _ _).mp used)
  · rw [endpoint, registry_mark, replayed, stampedWord]
    rfl

open Cordis.PaperTraceEquations (StepLabel)

/-- Interpret the accepted event label from the source's two raw cuts. -/
def acceptedLabel (before after : Cordis.RealmSource.Rows α) :
    Cordis.PaperLiveHistory.Label α → Option (StepLabel A)
  | .insert actor _ => some ⟨.insert, actor⟩
  | .host (.prepare _ _) | .host (.commit _ _ none) => none
  | .host (.retire actor) =>
    if (Cordis.PaperInverseExecution.findRow before actor).isSome then some ⟨.retire, actor⟩ else none
  | .host (.prune actor) =>
    if (Cordis.PaperInverseExecution.findRow after actor).isSome then none else some ⟨.remove, actor⟩
  | .host (.commit actor _ (some result)) =>
    (Cordis.PaperLiveTrace.label result.rule).map (fun rule => ⟨rule, actor⟩)

theorem acceptedLabel_projects (before after : Cordis.RealmSource.Rows α)
    (event : Cordis.PaperLiveHistory.Label α) (step : Option (StepLabel A)) :
    Cordis.PaperLiveTrace.Projects before after event step ↔ step = acceptedLabel before after event := by
  cases event with
  | insert => rfl
  | host event => cases event <;> first | rfl | (rename_i result; cases result <;> rfl)

private def recordAccepted (before after : Snapshot α World) (event : Cordis.PaperLiveHistory.Label α) :
    List (RecordedStep α World) :=
  (acceptedLabel before.rows after.rows event).toList.map fun label => ⟨before, after, event, label⟩

/-- Read the accepted snapshots in source execution order. Every raw
event contributes its actual accepted record or the empty list. -/
inductive AcceptedRecords (host : Cordis.PaperStepExecution.Host α World) (fresh : D) :
    Snapshot α World → List (Cordis.PaperLiveHistory.Label α) →
      List (RecordedStep α World) → Snapshot α World → Prop
  | nil (state : Snapshot α World) : AcceptedRecords host fresh state [] [] state
  | cons {before middle after : Snapshot α World}
      {event : Cordis.PaperLiveHistory.Label α} {events : List (Cordis.PaperLiveHistory.Label α)}
      {steps : List (RecordedStep α World)} :
      Cordis.PaperLiveHistory.Event host fresh before event middle →
      AcceptedRecords host fresh middle events steps after →
      AcceptedRecords host fresh before (event :: events) (recordAccepted before middle event ++ steps) after

/-- Source history supplies the accepted records, independently of any
interpretation of callbacks, accumulator tokens, or unload endpoints. -/
theorem accepted_records {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    (history : Live host fresh before events after) :
    ∃ steps, AcceptedRecords host fresh before events steps after := by
  induction history with
  | nil state => exact ⟨[], .nil state⟩
  | cons event _ ih =>
    obtain ⟨steps, recorded⟩ := ih
    exact ⟨_, .cons event recorded⟩

/-- On histories also admitted by the ordinary adapter, both constructions
retain the same snapshots and accepted event labels. -/
theorem accepted_of_projected {model : Model} {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : ProjectedHistory model callbacks host fresh before events steps after) :
    AcceptedRecords host fresh before events steps after := by
  induction history with
  | nil state => exact .nil state
  | @cons before middle after event events step steps ran _ _ projected _ _ _ _ _ _ ih =>
    have selected := (acceptedLabel_projects before.rows middle.rows event step).mp projected
    have recorded := AcceptedRecords.cons ran ih
    unfold recordAccepted at recorded
    rw [← selected] at recorded
    cases step <;> exact recorded

/-- Each accepted record carries its actual source event, saved preparation,
and intervening-retirement evidence. These are the inputs to the guarded
unload projection. -/
theorem AcceptedRecords.source_event {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh before events steps after)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (step : RecordedStep α World) (member : step ∈ steps) :
    step.source ∈ events ∧ Cordis.PaperLiveHistory.Event host fresh step.before step.source step.after ∧
      Cordis.PaperLiveTrace.Projects step.before.rows step.after.rows step.source (some step.target) ∧
      Cordis.PaperHostTrace.SavedPreparation host fresh step.before ∧
      Cordis.PaperHostTrace.PendingRetirements step.before := by
  induction history with
  | nil => cases member
  | @cons before middle after event events steps ran _ ih =>
    rcases List.mem_append.mp member with now | later
    · unfold recordAccepted at now
      cases selected : acceptedLabel before.rows middle.rows event with
      | none => simp [selected] at now
      | some target =>
        have exactStep : step = ⟨before, middle, event, target⟩ := by simpa [selected] using now
        subst step
        exact ⟨List.mem_cons_self, ran, (acceptedLabel_projects _ _ _ _).mpr selected.symm, saved, races⟩
    · have next : Cordis.PaperHostTrace.SavedPreparation host fresh middle ∧
          Cordis.PaperHostTrace.PendingRetirements middle := by
        cases ran with
        | insert => simp [Cordis.PaperHostTrace.SavedPreparation, Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle]
        | host ran => exact ⟨ran.savedPreparation saved, ran.pendingRetirements races⟩
      obtain ⟨seen, ran, projected, prepared, retired⟩ := ih next.1 next.2 later
      exact ⟨List.mem_cons_of_mem _ seen, ran, projected, prepared, retired⟩

/-- Name uniqueness holds at each accepted cut and at the source of its
pending preparation, even when intervening retirements move the live cut. -/
theorem AcceptedRecords.unique_names {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh before events steps after)
    (unique : (before.rows.map Prod.fst).Nodup)
    (savedUnique : ∀ work, before.pending = some work → (work.source.map Prod.fst).Nodup)
    (step : RecordedStep α World) (member : step ∈ steps) :
    (step.before.rows.map Prod.fst).Nodup ∧ (step.after.rows.map Prod.fst).Nodup ∧
      ∀ work, step.before.pending = some work → (work.source.map Prod.fst).Nodup := by
  induction history with
  | nil => cases member
  | @cons before middle after event events steps ran _ ih =>
    have next := ran.unique_names unique
    rcases List.mem_append.mp member with now | later
    · unfold recordAccepted at now
      cases selected : acceptedLabel before.rows middle.rows event with
      | none => simp [selected] at now
      | some target =>
        have exactStep : step = ⟨before, middle, event, target⟩ := by simpa [selected] using now
        subst step
        exact ⟨unique, next, savedUnique⟩
    · apply ih next _ later
      intro work found
      cases ran with
      | insert => cases found
      | host ran =>
        cases ran with
        | @prepare _ _ _ _ choice _ _ =>
          cases choice <;> cases found
          exact unique
        | retire => exact savedUnique work found
        | commit | prune => cases found

open Cordis.PaperCommitCorrespondence (Committed commitWith prepareEnv Action controlValue)
open Cordis.PaperCommitRows (executeCommitRows rawPrepared readControl updateRows)
open Cordis.PaperStepExecution (Prepared commitPrepared)

/-- Ordinary successful commits report exactly one recognized lifecycle
label. The error-free premise excludes the runtime raise and cleanup
failure branches, which have separate source labels. -/
private theorem ordinary_commit_labels (rows : Cordis.RealmSource.Rows α)
    (actor : A) (prepared : Prepared α)
    (result : Committed (Cordis.RealmSource.Rows α) D)
    (clean : prepared.error = none)
    (ran : commitPrepared rows actor prepared = some (some result)) :
    let label := Cordis.PaperLiveTrace.label result.rule
    label.isSome = true ∧
      (label = some .begin ↔ prepared.action = .begin) ∧
      (label = some .leave ↔ prepared.action = .leave) ∧
      (label = some .unload ↔ prepared.action = .unload) := by
  unfold commitPrepared executeCommitRows commitWith at ran
  simp only [rawPrepared, clean, Option.getD_none] at ran
  cases found : readControl rows actor with
  | none => simp [found, Bind.bind, Option.bind] at ran
  | some entry =>
    simp only [found, Bind.bind, Option.bind] at ran
    cases action : prepared.action
    all_goals simp only [action, Action.label, controlValue, Cordis.CoreRegistrySource.nil,
      Cordis.CoreSource.Value.truthy, Bool.false_eq_true, if_false] at ran
    all_goals try
      have expression (args : Cordis.PaperCommitCorrespondence.Prepared A D)
          (noError : args.error = .nil) :
          Cordis.LandingSource.runExpression 1 (prepareEnv args) entry =
            some (.keyword (if Cordis.LandingSource.isStale (prepareEnv args) entry then ":L-Divert"
              else if (prepareEnv args "next").isSome then ":L-Iter" else ":L-Finish")) := by
        rw [Cordis.LandingSource.runExpression, Cordis.LandingSource.source_control]
        change Cordis.CoreSource.eval (prepareEnv args) entry Cordis.LandingSource.landingRule = _
        have errorValue : prepareEnv args "error" = .nil := noError
        rw [Cordis.LandingSource.landing_rule, errorValue]
        rfl
      rw [expression _ rfl] at ran
    all_goals repeat' (first | contradiction | subst result | simp only [Pure.pure, Option.some.injEq] at ran | split at ran)
    all_goals first
      | (simp [Cordis.PaperLiveTrace.label]; done)
      | (split <;> first | (simp [Cordis.PaperLiveTrace.label]; done) | split <;> simp [Cordis.PaperLiveTrace.label])

/-- A successful commit must report a recognized paper rule. Scheduling
events without an accepted label otherwise preserve the raw rows. -/
private theorem ignored_preserves_rows {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {event : Cordis.PaperLiveHistory.Label α}
    (ran : Cordis.PaperLiveHistory.Event host fresh before event after)
    (ordinary : Ordinary event)
    (ignored : acceptedLabel before.rows after.rows event = none) :
    after.rows = before.rows := by
  cases ran with
  | insert => cases ignored
  | host ran =>
    cases ran with
    | prepare => rfl
    | @commit rows world work result performed =>
      cases result with
      | none => rfl
      | some result =>
        have label := (ordinary_commit_labels rows work.actor work.prepared result ordinary performed).1
        obtain ⟨rule, selected⟩ := Option.isSome_iff_exists.mp label
        simp [acceptedLabel, selected] at ignored
    | @retire rows changed world pending actor retired =>
      have absent : Cordis.PaperInverseExecution.findRow rows actor = none := by
        cases found : Cordis.PaperInverseExecution.findRow rows actor with
        | none => rfl
        | some row => simp [acceptedLabel, found] at ignored
      rw [Cordis.PaperHostStep.retireRows_absent _ _ absent] at retired
      exact (Option.some.inj retired).symm
    | @prune rows changed world actor pruned =>
      unfold Cordis.PaperHostStep.pruneActor at pruned
      obtain ⟨row, found, guard⟩ := Option.bind_eq_some_iff.mp pruned
      obtain ⟨value, evaluated, branch⟩ := Option.bind_eq_some_iff.mp guard
      by_cases remove : value.truthy = true
      · rw [if_pos remove] at branch
        have absent : Cordis.PaperInverseExecution.findRow changed actor = none := by
          rw [← Option.some.inj branch]
          unfold Cordis.PaperInverseExecution.findRow
          rw [Option.map_eq_none_iff, List.find?_eq_none]
          intro pair member
          have distinct := (List.mem_filter.mp member).2
          simp_all
        simp [acceptedLabel, Snapshot.idle, absent] at ignored
      · rw [if_neg remove] at branch
        exact (Option.some.inj branch).symm

/-- Equality of the raw registry cuts on either side of every skipped event
gives one registry sequence for the accepted records. The final cut is the
actual source endpoint, including any trailing ignored events. -/
theorem AcceptedRecords.registry_cuts {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh before events steps after)
    (ordinary : ∀ event ∈ events, Ordinary event) :
    ∃ cuts : Nat → Cordis.RealmSource.Rows α,
      cuts 0 = before.rows ∧ cuts steps.length = after.rows ∧
      ∀ t (within : t < steps.length), cuts t = steps[t].before.rows ∧ cuts (t + 1) = steps[t].after.rows := by
  induction history with
  | nil state =>
    exact ⟨fun _ => state.rows, rfl, rfl, fun _ impossible => False.elim (Nat.not_lt_zero _ impossible)⟩
  | @cons before middle after event events steps ran _ ih =>
    obtain ⟨cuts, start, finish, aligned⟩ :=
      ih (fun event member => ordinary event (List.mem_cons_of_mem _ member))
    cases chosen : acceptedLabel before.rows middle.rows event with
    | none =>
      have same := ignored_preserves_rows ran (ordinary event List.mem_cons_self) chosen
      simpa only [recordAccepted, chosen, Option.toList_none, List.map_nil, List.nil_append] using
        (show ∃ cuts : Nat → Cordis.RealmSource.Rows α, cuts 0 = before.rows ∧
          cuts steps.length = after.rows ∧
          ∀ t (within : t < steps.length), cuts t = steps[t].before.rows ∧ cuts (t + 1) = steps[t].after.rows from
          ⟨cuts, start.trans same, finish, aligned⟩)
    | some target =>
      simp only [recordAccepted, chosen, Option.toList_some, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append]
      let full : Nat → Cordis.RealmSource.Rows α
        | 0 => before.rows
        | t + 1 => cuts t
      refine ⟨full, rfl, finish, ?_⟩
      intro t within
      cases t with
      | zero => exact ⟨rfl, start⟩
      | succ t => exact aligned t (Nat.lt_of_succ_lt_succ within)

/-- Cutting just after an accepted record gives its exact raw suffix,
including any preparations that occur before the next accepted step. -/
theorem AcceptedRecords.after_record {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)} (history : AcceptedRecords host fresh before events steps after)
    (t : Nat) (bounded : t < steps.length) :
    ∃ earlier remaining,
      events = earlier ++ steps[t].source :: remaining ∧
      Cordis.PaperLiveHistory.History host fresh before (earlier ++ [steps[t].source]) steps[t].after ∧
      AcceptedRecords host fresh steps[t].after remaining (steps.drop (t + 1)) after := by
  induction history generalizing t with
  | nil => simp at bounded
  | @cons before middle after event events steps ran _ ih =>
    cases chosen : acceptedLabel before.rows middle.rows event with
    | none =>
      simp only [recordAccepted, chosen, Option.toList_none, List.map_nil, List.nil_append] at bounded ⊢
      obtain ⟨earlier, remaining, joined, through, suffix⟩ := ih t bounded
      exact ⟨event :: earlier, remaining, congrArg (event :: ·) joined, .cons ran through, suffix⟩
    | some target =>
      simp only [recordAccepted, chosen, Option.toList_some, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append] at bounded ⊢
      cases t with
      | zero => exact ⟨[], events, rfl, .cons ran (.nil _), by assumption⟩
      | succ t =>
        obtain ⟨earlier, remaining, joined, through, suffix⟩ := ih t (Nat.lt_of_succ_lt_succ bounded)
        exact ⟨event :: earlier, remaining, congrArg (event :: ·) joined, .cons ran through, suffix⟩

/-- Forgetting the accepted labels leaves the original scheduler history. -/
theorem AcceptedRecords.live {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh before events steps after) :
    Live host fresh before events after := by
  induction history with
  | nil state => exact .nil state
  | cons event _ ih => exact .cons event ih

/-- Cut immediately before an accepted record, preserving the ignored raw
events, including the preparation for the next accepted commit. -/
theorem AcceptedRecords.before_record {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)} (history : AcceptedRecords host fresh before events steps after)
    (t : Nat) (bounded : t < steps.length) :
    ∃ earlier remaining,
      events = earlier ++ steps[t].source :: remaining ∧
      AcceptedRecords host fresh before earlier (steps.take t) steps[t].before := by
  induction history generalizing t with
  | nil => simp at bounded
  | @cons before middle after event events steps ran _ ih =>
    cases chosen : acceptedLabel before.rows middle.rows event with
    | none =>
      simp only [recordAccepted, chosen, Option.toList_none, List.map_nil, List.nil_append] at bounded ⊢
      obtain ⟨earlier, remaining, joined, prefixRun⟩ := ih t bounded
      have extended := AcceptedRecords.cons ran prefixRun
      simpa only [recordAccepted, chosen, Option.toList_none, List.map_nil, List.nil_append] using
        (show ∃ prior suffix, event :: events = prior ++ steps[t].source :: suffix ∧
            AcceptedRecords host fresh before prior (recordAccepted before middle event ++ steps.take t)
              steps[t].before from
          ⟨event :: earlier, remaining, congrArg (event :: ·) joined, extended⟩)
    | some target =>
      simp only [recordAccepted, chosen, Option.toList_some, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append] at bounded ⊢
      cases t with
      | zero => exact ⟨[], events, rfl, .nil _⟩
      | succ t =>
        obtain ⟨earlier, remaining, joined, prefixRun⟩ := ih t (Nat.lt_of_succ_lt_succ bounded)
        refine ⟨event :: earlier, remaining, congrArg (event :: ·) joined, ?_⟩
        simpa only [recordAccepted, chosen, Option.toList_some, List.map_cons, List.map_nil, List.cons_append,
          List.nil_append, List.take_succ_cons] using AcceptedRecords.cons ran prefixRun

/-- Presence at the accepted records and at the two endpoints entails
presence at every raw scheduler cut. Ignored events preserve the rows. -/
theorem AcceptedRecords.retained_name {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)} (history : AcceptedRecords host fresh before events steps after)
    (name : A) (ordinary : ∀ event ∈ events, Ordinary event)
    (initial : (Cordis.PaperInverseExecution.findRow before.rows name).isSome = true)
    (endpoint : (Cordis.PaperInverseExecution.findRow after.rows name).isSome = true)
    (survives : ∀ step ∈ steps, (Cordis.PaperInverseExecution.findRow step.after.rows name).isSome = true) :
    Cordis.PaperLiveTrace.Retained host fresh name before events after := by
  induction history with
  | nil => exact .nil _ initial
  | @cons before middle after event rest steps ran _ ih =>
    have subsequent : (Cordis.PaperInverseExecution.findRow middle.rows name).isSome = true := by
      cases selected : acceptedLabel before.rows middle.rows event with
      | none =>
        rw [ignored_preserves_rows ran (ordinary _ List.mem_cons_self) selected]
        exact initial
      | some target =>
        exact survives ⟨before, middle, event, target⟩ (by simp [recordAccepted, selected])
    exact .cons initial ran (ih (fun e member => ordinary e (List.mem_cons_of_mem _ member)) subsequent endpoint
      (fun step member => survives step (List.mem_append_right _ member)))

/-- A recorded capture replays the actual preparation at its source
snapshot, even when the ordinary paper history adapter cannot be used. -/
theorem AcceptedRecords.capture_replays {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh before events steps after)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (ordinary : ∀ event ∈ events, Ordinary event)
    (step : RecordedStep α World) (member : step ∈ steps) (token : Token α)
    (captured : Cordis.PaperLiveTrace.CapturesToken step.source step.target.actor token) :
    ∃ work row landed, step.before.pending = some work ∧ work.actor = step.target.actor ∧
      Cordis.PaperInverseExecution.findRow work.source work.actor = some row ∧
      Cordis.PaperStepExecution.replayIteration host.forward work.source work.actor row fresh
        (Cordis.PaperLiveRegistry.read row ":iterator") work.world = some (.ok landed, step.before.world) ∧
      landed.undo = some token ∧ landed.error = none := by
  obtain ⟨seen, ran, _, prepared, _⟩ := history.source_event saved races step member
  obtain ⟨work, row, landed, pending, acting, found, replay, undo, clean⟩ :=
    captured.replays ran (ordinary _ seen) prepared
  refine ⟨work, row, landed, pending, acting, ?_, ?_, undo, clean⟩
  · rw [acting]
    exact found
  · rw [acting]
    exact replay

/-- A retirement token returned by a checked replay comes from a child
allocation. The allocation identity is the one written into the child's
row and the one carried by the returned inverse token. -/
theorem retirement_capture_allocation
    (host : Cordis.PaperIterationExecution.Host α World)
    (rows : Cordis.RealmSource.Rows α) (actor child : A) (row : Cordis.RealmSource.Row α)
    (fresh stage token : D) (world after : World) (result : Cordis.PaperIterationExecution.Result α)
    (found : Cordis.PaperInverseExecution.findRow rows actor = some row)
    (ran : Cordis.PaperStepExecution.replayIteration host rows actor row fresh stage world =
      some (.ok result, after))
    (saved : result.undo = some (.retire child token)) (ordinary : result.error = none) :
    ∃ declaration payload middle,
      Cordis.PaperLiveChild.Birth host row fresh payload world middle child declaration token ∧
      result.edits = (Cordis.PaperIterationExecution.childEdit actor child declaration token).edits := by
  obtain ⟨entry, entries, operation, next, landed, middle, _, _, _, performed, continued⟩ :=
    Cordis.PaperLivePrimitive.replay_stage host rows actor row fresh stage world after result found ran
  obtain ⟨edits, undo, _⟩ :=
    Cordis.PaperLivePrimitive.continuation_shape host landed next stage middle after result continued ordinary
  have capture := undo.symm.trans saved
  cases operation with
  | unit =>
    rw [Cordis.PaperIterationExecution.primitive_unit] at performed
    cases performed
    cases capture
  | provide key value =>
    obtain ⟨_, _, shape, _⟩ := Cordis.PaperLivePrimitive.provision_primitive host entries entry row actor
      key fresh stage value world middle landed performed
    rw [shape] at capture
    cases capture
  | operate logical callback contextual =>
    obtain ⟨_, _, _, shape⟩ := Cordis.PaperLiveOperate.primitive_reply host entries entry row actor
      logical fresh stage callback contextual world middle landed performed
    rw [shape] at capture
    cases capture
  | instantiate payload =>
    obtain ⟨name, declaration, identity, _, drawn, inherited, _, shape, named, inheritedChild, allocated⟩ :=
      Cordis.PaperIterationExecution.instantiated_capture host entries entry row actor fresh stage payload
        world middle landed performed
    rw [shape] at capture
    change some (Token.retire name identity) = some (.retire child token) at capture
    cases capture
    exact ⟨declaration, payload, middle, ⟨drawn, inherited, named, inheritedChild, allocated⟩, edits.trans (congrArg _ shape)⟩
  | raise | unknown =>
    unfold Cordis.PaperIterationExecution.livePrimitive Cordis.PaperIterationExecution.primitive at performed
    simp [Cordis.PaperIterationExecution.run_throw] at performed

/-- The accepted record carrying a retirement token also supplies its
concrete allocation and the exact child edit. -/
theorem AcceptedRecords.retirement_allocation
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh before events steps after)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (ordinary : ∀ event ∈ events, Ordinary event)
    (step : RecordedStep α World) (member : step ∈ steps) (child : A) (token : D)
    (captured : Cordis.PaperLiveTrace.CapturesToken step.source step.target.actor (.retire child token)) :
    ∃ work row result declaration payload middle,
      step.before.pending = some work ∧ work.actor = step.target.actor ∧
      Cordis.PaperLiveChild.Birth host.forward row fresh payload work.world middle child declaration token ∧
      result.edits = (Cordis.PaperIterationExecution.childEdit work.actor child declaration token).edits ∧
      Cordis.PaperStepExecution.replayIteration host.forward work.source work.actor row fresh
        (Cordis.PaperLiveRegistry.read row ":iterator") work.world = some (.ok result, step.before.world) := by
  obtain ⟨work, row, result, pending, actor, found, ran, tokenSaved, clean⟩ :=
    history.capture_replays saved races ordinary step member (.retire child token) captured
  obtain ⟨declaration, payload, middle, allocated, edits⟩ :=
    retirement_capture_allocation host.forward _ _ child row fresh _ token _ _ result found ran tokenSaved clean
  exact ⟨work, row, result, declaration, payload, middle, pending, actor, allocated, edits, ran⟩

private theorem successful_inverse_preserves_field
    (host : Cordis.PaperInverseExecution.Host α World) (token : Token α)
    (before after : Cordis.PaperInverseExecution.Fields α) (world next : World)
    (ran : Cordis.PaperInverseExecution.applyInverse host token before world = some (.ok after, next))
    (name field : A) (notTable : field ≠ .keyword ":table") (notRetired : field ≠ .keyword ":retired") :
    after name field = before name field := by
  cases token <;> simp only [Cordis.PaperInverseExecution.applyInverse] at ran
  all_goals repeat' (first | contradiction | split at ran)
  all_goals cases ran <;> simp [Cordis.PaperInverseExecution.updateField, notTable, notRetired]

/-- Successful cleanup accumulates only legal cleanup patches. This
argument applies to the executable stack, with its actual identity tests. -/
private theorem successful_cleanup_patches (host : Cordis.PaperInverseExecution.Host α World)
    (rows edits : Cordis.RealmSource.Rows α) (actor : A) (tables : Cordis.PaperInverseExecution.BindingTables rows)
    (stack : List (Token α)) (world after : World) (landed : UnloadResult α)
    (admitted : Cordis.PaperInverseExecution.CleanupPatches edits)
    (ran : sourceRun host rows actor stack edits world = some (landed, after))
    (ordinary : landed.error = none) :
    Cordis.PaperInverseExecution.CleanupPatches landed.edits ∧
    ∀ name field, field ≠ .keyword ":table" → field ≠ .keyword ":retired" →
      Cordis.PaperInverseExecution.rowField (landed.edits.foldl Cordis.RealmSource.writeRow rows) name field =
      Cordis.PaperInverseExecution.rowField (edits.foldl Cordis.RealmSource.writeRow rows) name field := by
  induction stack generalizing edits world with
  | nil =>
    cases ran
    exact ⟨admitted, fun _ _ _ _ => rfl⟩
  | cons token rest ih =>
    have current (owner : A) : Cordis.PaperInverseExecution.currentTable rows edits owner = .scalar .nil ∨
        ∃ table, Cordis.PaperInverseExecution.currentTable rows edits owner = .map table := by
      unfold Cordis.PaperInverseExecution.currentTable
      cases patched : Cordis.PaperInverseExecution.rowField edits owner (.keyword ":table") with
      | none => exact tables owner
      | some value =>
        have map := admitted.2.1 owner value patched
        cases value <;> simp_all [Cordis.CoreRegistrySource.Datum.isMap, Cordis.CoreRegistrySource.Datum.truthy]
    have inverseProof := Cordis.PaperInverseExecution.inverse_matches host rows edits token world admitted current
    cases applied : Cordis.PaperInverseExecution.inverse host rows edits token world with
    | none =>
      unfold Cordis.PaperInverseExecution.inverse at applied
      simp only [runStack, applied] at ran
      cases ran
    | some result =>
      obtain ⟨answer, nextWorld⟩ := result
      cases answer with
      | error error =>
        unfold Cordis.PaperInverseExecution.inverse at applied
        simp only [runStack, applied] at ran
        cases ran
        cases ordinary
      | ok changed =>
        have valid := inverseProof.2 changed nextWorld applied
        have fields := inverseProof.1
        rw [applied] at fields
        have modeled : Cordis.PaperInverseExecution.applyInverse host token
            (Cordis.PaperInverseExecution.rowField (edits.foldl Cordis.RealmSource.writeRow rows)) world =
            some (.ok (Cordis.PaperInverseExecution.rowField (changed.foldl Cordis.RealmSource.writeRow rows)), nextWorld) :=
          fields.symm
        unfold Cordis.PaperInverseExecution.inverse at applied
        have suffix := ih changed nextWorld valid (by simpa only [runStack, applied, Option.bind_some] using ran)
        exact ⟨suffix.1, fun name field notTable notRetired =>
          (suffix.2 name field notTable notRetired).trans
            (successful_inverse_preserves_field host token _ _ _ _ modeled name field notTable notRetired)⟩

private theorem unload_overlay_retains_field {host : Cordis.PaperStepExecution.Host α World}
    {fresh : D} {before : Snapshot α World} (work : Cordis.PaperHostTrace.Pending α World)
    (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (unloading : work.prepared.action = .unload) (ordinary : work.prepared.error = none)
    (callbacks : Callbacks α) (represented : Represents callbacks before.rows)
    (name field : A) (notTable : field ≠ .keyword ":table") (notRetired : field ≠ .keyword ":retired") :
    Cordis.PaperInverseExecution.rowField (work.prepared.edits.foldl Cordis.RealmSource.writeRow before.rows) name field =
      Cordis.PaperInverseExecution.rowField before.rows name field := by
  obtain ⟨_, stack, _, _, frozen⟩ := Cordis.PaperLiveReplay.unload_commit_stack
    saved races work pending unloading ordinary
  have actual := Cordis.PaperLiveUnload.scheduled_unload_run work pending saved races ordinary stack frozen
  have tables : Cordis.PaperInverseExecution.BindingTables before.rows := by
    intro owner
    cases found : Cordis.PaperInverseExecution.findRow before.rows owner with
    | none => exact Or.inl (by simp [Cordis.PaperInverseExecution.rowField, found])
    | some row =>
      obtain ⟨fiber, decoded⟩ := represented owner row found
      obtain ⟨entry, parsed, _⟩ := Option.bind_eq_some_iff.mp decoded
      exact Or.inr ⟨entry.table, by
        simp [Cordis.PaperInverseExecution.rowField, found, Cordis.PaperReplayProvenance.decoded_table row entry parsed]⟩
  have patches := successful_cleanup_patches host.inverse before.rows [] work.actor tables stack
    work.world before.world _ Cordis.PaperInverseExecution.cleanupPatches_nil actual rfl
  exact patches.2 name field notTable notRetired

/-- The actual prepared unload and commit preserve every raw identity
field. The proof admits cleanup that skips stale retirement tokens. -/
theorem committed_unload_identities {host : Cordis.PaperStepExecution.Host α World}
    {fresh : D} {before : Snapshot α World} (work : Cordis.PaperHostTrace.Pending α World)
    (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (unloading : work.prepared.action = .unload) (ordinary : work.prepared.error = none)
    (callbacks : Callbacks α) (represented : Represents callbacks before.rows)
    (result : Committed (Cordis.RealmSource.Rows α) D)
    (committed : commitPrepared before.rows work.actor work.prepared = some (some result)) :
    ∀ name, Cordis.PaperInverseExecution.rowField result.state name (.keyword ":identity") =
      Cordis.PaperInverseExecution.rowField before.rows name (.keyword ":identity") := by
  intro name
  have frame := Cordis.PaperCommitRows.executeCommitRows_frame before.rows work.prepared.edits
    work.actor work.prepared.action work.prepared.wanted ((work.prepared.undo.map Token.encode).getD (.scalar .nil))
    (work.prepared.next.getD (.scalar .nil)) (work.prepared.error.getD (.scalar .nil)) name ":identity"
    (by decide) committed
  apply frame.trans
  exact unload_overlay_retains_field work pending saved races unloading ordinary callbacks represented
    name (.keyword ":identity")
    (fun eq => (by decide : ":identity" ≠ ":table") (Cordis.CoreRegistrySource.Atom.keyword.inj eq))
    (fun eq => (by decide : ":identity" ≠ ":retired") (Cordis.CoreRegistrySource.Atom.keyword.inj eq))

/-- A successful unload preserves the phase and literal saved stack at
every foreign row. The guarded retirements and binding inverses affect
neither field. -/
theorem committed_unload_foreign_field {host : Cordis.PaperStepExecution.Host α World}
    {fresh : D} {before : Snapshot α World} (work : Cordis.PaperHostTrace.Pending α World)
    (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (unloading : work.prepared.action = .unload) (ordinary : work.prepared.error = none)
    (callbacks : Callbacks α) (represented : Represents callbacks before.rows)
    (result : Committed (Cordis.RealmSource.Rows α) D)
    (committed : commitPrepared before.rows work.actor work.prepared = some (some result))
    (name field : A) (foreign : name ≠ work.actor)
    (notTable : field ≠ .keyword ":table") (notRetired : field ≠ .keyword ":retired") :
    Cordis.PaperInverseExecution.rowField result.state name field =
      Cordis.PaperInverseExecution.rowField before.rows name field := by
  have frame := Cordis.PaperCommitRows.executeCommitRows_foreign_row before.rows work.prepared.edits
    work.actor name work.prepared.action work.prepared.wanted ((work.prepared.undo.map Token.encode).getD (.scalar .nil))
    (work.prepared.next.getD (.scalar .nil)) (work.prepared.error.getD (.scalar .nil)) foreign committed
  exact (congrArg (·.bind fun row => Cordis.CoreRegistrySource.lookup row field) frame).trans
    (unload_overlay_retains_field work pending saved races unloading ordinary callbacks represented
      name field notTable notRetired)

/-- The forward overlay changes only a binding table on an existing row.
A child edit inserts at a name absent from both the source and live cuts. -/
private theorem forward_overlay_retains_field
    {source live patches : Cordis.RealmSource.Rows α} {actor : A} {requests : List A}
    (footprint : Cordis.PaperLiveStageEdits.Footprint source actor patches)
    (race : Cordis.PaperHostStep.Retirements source requests live)
    (name : A) (present : (Cordis.PaperInverseExecution.findRow live name).isSome = true)
    (field : A) (outside : field ≠ .keyword ":table") :
    Cordis.PaperInverseExecution.rowField (patches.foldl Cordis.RealmSource.writeRow live) name field =
      Cordis.PaperInverseExecution.rowField live name field := by
  cases footprint with
  | empty => rfl
  | table owner table _ =>
    change Cordis.PaperInverseExecution.rowField
      (Cordis.RealmSource.writeRow live (owner, [(.keyword ":table", .map table)])) name field = _
    by_cases atOwner : name = owner
    · subst name
      obtain ⟨row, found⟩ := Option.isSome_iff_exists.mp present
      unfold Cordis.PaperInverseExecution.rowField
      rw [Cordis.PaperInverseExecution.findRow_write_self, found]
      simp only [Option.getD_some, Option.bind_some]
      rw [Cordis.PaperInverseExecution.fields_lookup _ _ _ (by simp)]
      simp [Cordis.CoreRegistrySource.lookup, Ne.symm outside]
    · unfold Cordis.PaperInverseExecution.rowField
      rw [Cordis.PaperInverseExecution.findRow_write_other _ _ _ _ atOwner]
  | child child declaration identity fresh different entries parsed valid =>
    have distinct : name ≠ child := by
      rintro rfl
      rw [race.domain name, fresh] at present
      cases present
    change Cordis.PaperInverseExecution.rowField
      (Cordis.RealmSource.writeRow live (child, _)) name field = _
    unfold Cordis.PaperInverseExecution.rowField
    rw [Cordis.PaperInverseExecution.findRow_write_other _ _ _ _ distinct]

/-- A successful forward commit preserves the raw identity of each
previously present row, even after a retirement during preparation. -/
theorem committed_forward_retains_identity {host : Cordis.PaperStepExecution.Host α World}
    {fresh : D} {before : Snapshot α World} (work : Cordis.PaperHostTrace.Pending α World)
    (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (lands : work.prepared.action = .land) (ordinary : work.prepared.error = none)
    (result : Committed (Cordis.RealmSource.Rows α) D)
    (committed : commitPrepared before.rows work.actor work.prepared = some (some result))
    (name : A) (present : (Cordis.PaperInverseExecution.findRow before.rows name).isSome = true) :
    Cordis.PaperInverseExecution.rowField result.state name (.keyword ":identity") =
      Cordis.PaperInverseExecution.rowField before.rows name (.keyword ":identity") := by
  obtain ⟨row, replayed, found, ran, prepared, _⟩ :=
    Cordis.PaperLiveLanding.saved_land_input host fresh before work pending saved lands ordinary
  have footprint : Cordis.PaperLiveStageEdits.Footprint work.source work.actor work.prepared.edits := by
    rw [prepared]
    exact Cordis.PaperLiveStageEdits.replay host.forward work.source work.actor row fresh
      (Cordis.PaperLiveRegistry.read row ":iterator") work.world before.world replayed found ran
  obtain ⟨_, race⟩ := races work pending
  have frame := Cordis.PaperCommitRows.executeCommitRows_frame before.rows work.prepared.edits
    work.actor work.prepared.action work.prepared.wanted ((work.prepared.undo.map Token.encode).getD (.scalar .nil))
    (work.prepared.next.getD (.scalar .nil)) (work.prepared.error.getD (.scalar .nil)) name ":identity"
    (by decide) committed
  exact frame.trans (forward_overlay_retains_field footprint race name present (.keyword ":identity")
    (fun eq => (by decide : ":identity" ≠ ":table") (Cordis.CoreRegistrySource.Atom.keyword.inj eq)))

/-- A forward commit preserves raw control fields at an already present
foreign row. In particular it preserves the literal accumulator and
phase, including opaque retirement tokens. -/
theorem committed_forward_foreign_field {host : Cordis.PaperStepExecution.Host α World}
    {fresh : D} {before : Snapshot α World} (work : Cordis.PaperHostTrace.Pending α World)
    (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (lands : work.prepared.action = .land) (ordinary : work.prepared.error = none)
    (result : Committed (Cordis.RealmSource.Rows α) D)
    (committed : commitPrepared before.rows work.actor work.prepared = some (some result))
    (name : A) (foreign : name ≠ work.actor)
    (present : (Cordis.PaperInverseExecution.findRow before.rows name).isSome = true)
    (field : A) (outside : field ≠ .keyword ":table") :
    Cordis.PaperInverseExecution.rowField result.state name field =
      Cordis.PaperInverseExecution.rowField before.rows name field := by
  obtain ⟨row, replayed, found, ran, prepared, _⟩ :=
    Cordis.PaperLiveLanding.saved_land_input host fresh before work pending saved lands ordinary
  have footprint : Cordis.PaperLiveStageEdits.Footprint work.source work.actor work.prepared.edits := by
    rw [prepared]
    exact Cordis.PaperLiveStageEdits.replay host.forward work.source work.actor row fresh
      (Cordis.PaperLiveRegistry.read row ":iterator") work.world before.world replayed found ran
  obtain ⟨_, race⟩ := races work pending
  have frame := Cordis.PaperCommitRows.executeCommitRows_foreign_row before.rows work.prepared.edits
    work.actor name work.prepared.action work.prepared.wanted ((work.prepared.undo.map Token.encode).getD (.scalar .nil))
    (work.prepared.next.getD (.scalar .nil)) (work.prepared.error.getD (.scalar .nil)) foreign committed
  exact (congrArg (·.bind fun row => Cordis.CoreRegistrySource.lookup row field) frame).trans
    (forward_overlay_retains_field footprint race name present field outside)

/-- The acting row of a forward commit keeps its exact raw word and
prepends the prepared token if one exists. A Unit landing leaves this
word unchanged, even if its commit diverts. -/
theorem committed_forward_stack {host : Cordis.PaperStepExecution.Host α World}
    {fresh : D} {before : Snapshot α World} (work : Cordis.PaperHostTrace.Pending α World)
    (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (lands : work.prepared.action = .land) (ordinary : work.prepared.error = none)
    (callbacks : Callbacks α) (represented : Represents callbacks before.rows)
    (result : Committed (Cordis.RealmSource.Rows α) D)
    (committed : commitPrepared before.rows work.actor work.prepared = some (some result))
    (stack : List (Token α))
    (prior : (Cordis.PaperInverseExecution.findRow before.rows work.actor).bind
      Cordis.PaperInverseExecution.readStack = some stack) :
    (Cordis.PaperInverseExecution.findRow result.state work.actor).bind
      Cordis.PaperInverseExecution.readStack = some (Cordis.PaperLiveLanding.words work.prepared.undo stack) := by
  obtain ⟨row, replayed, found, ran, prepared, _⟩ :=
    Cordis.PaperLiveLanding.saved_land_input host fresh before work pending saved lands ordinary
  have footprint : Cordis.PaperLiveStageEdits.Footprint work.source work.actor work.prepared.edits := by
    rw [prepared]
    exact Cordis.PaperLiveStageEdits.replay host.forward work.source work.actor row fresh
      (Cordis.PaperLiveRegistry.read row ":iterator") work.world before.world replayed found ran
  obtain ⟨live, present, stored⟩ := Option.bind_eq_some_iff.mp prior
  obtain ⟨entry, parsed⟩ := Cordis.PaperLiveTarget.entry_at callbacks before.rows work.actor live represented present
  obtain ⟨editedRow, _, edited, _, _, _, sameStack, _⟩ :=
    Cordis.PaperLiveLanding.overlay_actor footprint live entry present parsed
  exact (Cordis.PaperLiveLanding.commit_stack before.rows _ work.actor live editedRow work.prepared stack
    lands ordinary present edited rfl (sameStack.trans stored) committed).2

private theorem child_edit_commits_identity
    (rows : Cordis.RealmSource.Rows α) (actor child : A)
    (prepared : Prepared α) (declaration : Cordis.PaperInsertionCorrespondence.Declaration α) (identity : D)
    (patches : prepared.edits = (Cordis.PaperIterationExecution.childEdit actor child declaration identity).edits)
    (result : Committed (Cordis.RealmSource.Rows α) D)
    (committed : commitPrepared rows actor prepared = some (some result)) :
    Cordis.PaperInverseExecution.rowField result.state child (.keyword ":identity") = some identity := by
  have frame := Cordis.PaperCommitRows.executeCommitRows_frame rows prepared.edits
    actor prepared.action prepared.wanted ((prepared.undo.map Token.encode).getD (.scalar .nil))
    (prepared.next.getD (.scalar .nil)) (prepared.error.getD (.scalar .nil)) child ":identity"
    (by decide) committed
  change Cordis.PaperInverseExecution.rowField result.state child (.keyword ":identity") =
    Cordis.PaperInverseExecution.rowField
      (prepared.edits.foldl Cordis.RealmSource.writeRow rows) child (.keyword ":identity") at frame
  rw [frame, patches]
  let patch := Cordis.CoreRegistrySource.put
    (Cordis.PaperInsertionCorrespondence.freshRow declaration actor) (.keyword ":identity") identity
  change Cordis.PaperInverseExecution.rowField (Cordis.RealmSource.writeRow rows (child, patch))
    child (.keyword ":identity") = some identity
  unfold Cordis.PaperInverseExecution.rowField
  rw [Cordis.PaperInverseExecution.findRow_write_self]
  simp only [Option.bind_some]
  have distinct : (patch.map Prod.fst).Nodup := by
    simp [patch, Cordis.PaperInsertionCorrespondence.freshRow, Cordis.CoreRegistrySource.put]
  rw [Cordis.PaperInverseExecution.fields_lookup _ _ _ distinct]
  simp [patch, Cordis.CoreRegistrySource.lookup_put_self]

/-- The identity field of a checked forward patch comes from exactly the
same allocation as its returned retirement token. -/
private theorem replay_identity_capture
    (host : Cordis.PaperIterationExecution.Host α World)
    (rows : Cordis.RealmSource.Rows α) (actor child : A) (row : Cordis.RealmSource.Row α)
    (fresh stage token : D) (world after : World) (result : Cordis.PaperIterationExecution.Result α)
    (found : Cordis.PaperInverseExecution.findRow rows actor = some row)
    (ran : Cordis.PaperStepExecution.replayIteration host rows actor row fresh stage world =
      some (.ok result, after))
    (identity : Cordis.PaperInverseExecution.rowField result.edits child (.keyword ":identity") = some token)
    (ordinary : result.error = none) :
    result.undo = some (.retire child token) := by
  obtain ⟨entry, entries, operation, next, landed, middle, _, _, _, performed, continued⟩ :=
    Cordis.PaperLivePrimitive.replay_stage host rows actor row fresh stage world after result found ran
  obtain ⟨edits, undo, _⟩ :=
    Cordis.PaperLivePrimitive.continuation_shape host landed next stage middle after result continued ordinary
  rw [edits] at identity
  rw [undo]
  cases operation with
  | unit =>
    rw [Cordis.PaperIterationExecution.primitive_unit] at performed
    cases performed
    simp [Cordis.PaperInverseExecution.rowField, Cordis.PaperInverseExecution.findRow] at identity
  | provide key value =>
    obtain ⟨_, _, shape, _⟩ := Cordis.PaperLivePrimitive.provision_primitive host entries entry row actor
      key fresh stage value world middle landed performed
    rw [shape] at identity
    by_cases same : actor = child <;>
      simp [Cordis.PaperIterationExecution.provisionEdit, Cordis.PaperInverseExecution.rowField,
        Cordis.PaperInverseExecution.findRow, Cordis.CoreRegistrySource.lookup, same] at identity
    exact False.elim ((by decide : ":table" ≠ ":identity") (Cordis.CoreRegistrySource.Atom.keyword.inj identity.1))
  | operate logical callback contextual =>
    obtain ⟨location, _, _, shape⟩ := Cordis.PaperLiveOperate.primitive_reply host entries entry row actor
      logical fresh stage callback contextual world middle landed performed
    rw [shape] at identity
    by_cases same : location.owner = child <;>
      simp [Cordis.PaperIterationExecution.operationEdit, Cordis.PaperInverseExecution.rowField,
        Cordis.PaperInverseExecution.findRow, Cordis.CoreRegistrySource.lookup, same] at identity
    exact False.elim ((by decide : ":table" ≠ ":identity") (Cordis.CoreRegistrySource.Atom.keyword.inj identity.1))
  | instantiate payload =>
    obtain ⟨name, declaration, opaqueId, _, _, _, _, shape, _, _, _⟩ :=
      Cordis.PaperIterationExecution.instantiated_capture host entries entry row actor fresh stage payload
        world middle landed performed
    rw [shape] at identity ⊢
    by_cases same : name = child
    · subst name
      have equal : opaqueId = token := by
        simp [Cordis.PaperIterationExecution.childEdit, Cordis.PaperInverseExecution.rowField,
          Cordis.PaperInverseExecution.findRow] at identity
        change Cordis.CoreRegistrySource.lookup
          (Cordis.CoreRegistrySource.put _ (.keyword ":identity") opaqueId) (.keyword ":identity") = some token at identity
        rw [Cordis.CoreRegistrySource.lookup_put_self] at identity
        exact Option.some.inj identity
      rw [equal]
      rfl
    · simp [Cordis.PaperIterationExecution.childEdit, Cordis.PaperInverseExecution.rowField,
        Cordis.PaperInverseExecution.findRow, same] at identity
  | raise | unknown =>
    unfold Cordis.PaperIterationExecution.livePrimitive Cordis.PaperIterationExecution.primitive at performed
    simp [Cordis.PaperIterationExecution.run_throw] at performed

/-- A forward commit that creates a name must install the checked child
edit at that name. The child's opaque identity is visible in the output
even when the parent diverts during the same commit. -/
theorem committed_forward_birth_identity {host : Cordis.PaperStepExecution.Host α World}
    {fresh : D} {before : Snapshot α World} (work : Cordis.PaperHostTrace.Pending α World)
    (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (lands : work.prepared.action = .land) (ordinary : work.prepared.error = none)
    (result : Committed (Cordis.RealmSource.Rows α) D)
    (committed : commitPrepared before.rows work.actor work.prepared = some (some result))
    (child : A) (absent : Cordis.PaperInverseExecution.findRow before.rows child = none)
    (present : (Cordis.PaperInverseExecution.findRow result.state child).isSome = true) :
    ∃ declaration identity,
      work.prepared.undo = some (.retire child identity) ∧
      work.prepared.edits = (Cordis.PaperIterationExecution.childEdit work.actor child declaration identity).edits ∧
      Cordis.PaperInverseExecution.rowField result.state child (.keyword ":identity") = some identity := by
  obtain ⟨row, replayed, found, ran, prepared, clean⟩ :=
    Cordis.PaperLiveLanding.saved_land_input host fresh before work pending saved lands ordinary
  have footprint : Cordis.PaperLiveStageEdits.Footprint work.source work.actor work.prepared.edits := by
    rw [prepared]
    exact Cordis.PaperLiveStageEdits.replay host.forward work.source work.actor row fresh
      (Cordis.PaperLiveRegistry.read row ":iterator") work.world before.world replayed found ran
  have existsOverlay :
      Cordis.PaperInverseExecution.findRow (work.prepared.edits.foldl Cordis.RealmSource.writeRow before.rows) child ≠ none := by
    intro missing
    have cannot := Cordis.PaperCommitRows.executeCommitRows_preserves_absence before.rows work.prepared.edits
      work.actor child work.prepared.action work.prepared.wanted ((work.prepared.undo.map Token.encode).getD (.scalar .nil))
      (work.prepared.next.getD (.scalar .nil)) (work.prepared.error.getD (.scalar .nil)) missing committed
    change Cordis.PaperInverseExecution.findRow result.state child = none at cannot
    rw [cannot] at present
    cases present
  obtain ⟨_, race⟩ := races work pending
  have shape : ∃ declaration identity,
      work.prepared.edits = (Cordis.PaperIterationExecution.childEdit work.actor child declaration identity).edits := by
    generalize patchEq : work.prepared.edits = patches at footprint existsOverlay ⊢
    cases footprint with
    | empty => exact False.elim (existsOverlay absent)
    | table owner table existing =>
      have distinct : child ≠ owner := by
        rintro rfl
        rw [← race.domain child, absent] at existing
        cases existing
      apply False.elim
      apply existsOverlay
      exact (Cordis.PaperInverseExecution.findRow_write_other _ _ _ _ distinct).trans absent
    | child name declaration identity fresh different entries parsed valid =>
      by_cases same : child = name
      · subst name
        exact ⟨declaration, identity, rfl⟩
      · exact False.elim (existsOverlay ((Cordis.PaperInverseExecution.findRow_write_other _ _ _ _ same).trans absent))
  obtain ⟨declaration, identity, patches⟩ := shape
  have hit : Cordis.PaperInverseExecution.rowField replayed.edits child (.keyword ":identity") = some identity := by
    have edits : work.prepared.edits = replayed.edits := congrArg Prepared.edits prepared
    rw [← edits, patches]
    simp [Cordis.PaperIterationExecution.childEdit, Cordis.PaperInverseExecution.rowField,
      Cordis.PaperInverseExecution.findRow]
    change Cordis.CoreRegistrySource.lookup
      (Cordis.CoreRegistrySource.put _ (.keyword ":identity") identity) (.keyword ":identity") = some identity
    exact Cordis.CoreRegistrySource.lookup_put_self _ _ _
  have captured := replay_identity_capture host.forward _ _ child row fresh _ identity _ _ replayed found ran hit clean
  refine ⟨declaration, identity, ?_, patches, ?_⟩
  · rw [prepared]
    exact captured
  · exact child_edit_commits_identity before.rows work.actor child work.prepared declaration identity patches result committed

private theorem exit_prepared_exact {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before : Snapshot α World} {callbacks : Callbacks α}
    (work : Cordis.PaperHostTrace.Pending α World) (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (exit : Cordis.PaperLiveLeave.Exit) (action : work.prepared.action = exit.action)
    (rep : Represents callbacks work.source) (names : Cordis.PaperLiveTrace.Named work.source) :
    work.prepared = Cordis.PaperLiveLeave.rawExit exit := by
  obtain ⟨row, found, phase, current⟩ := Cordis.PaperLiveLeave.saved_exit_input
    host fresh _ work exit pending saved action rep names.1 names.2
  have selected := Cordis.PaperLiveLeave.select_exit work.source work.actor row exit found phase current
  have prepared := (Cordis.PaperLiveLeave.prepare_exit host work.source work.actor exit
    Cordis.CoreRegistrySource.nil fresh work.world selected).1
  have same := Prod.mk.inj (Option.some.inj ((saved work pending).symm.trans prepared))
  exact Cordis.PaperStepExecution.Preparation.ready.inj same.1

private theorem exit_edits_empty {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before : Snapshot α World} {callbacks : Callbacks α}
    (work : Cordis.PaperHostTrace.Pending α World) (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (exit : Cordis.PaperLiveLeave.Exit) (action : work.prepared.action = exit.action)
    (rep : Represents callbacks work.source) (names : Cordis.PaperLiveTrace.Named work.source) :
    work.prepared.edits = [] := by
  rw [exit_prepared_exact work pending saved exit action rep names]
  cases exit <;> rfl

private theorem retained_event_identity {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {event : Cordis.PaperLiveHistory.Label α}
    (ran : Cordis.PaperLiveHistory.Event host fresh before event after) (ordinary : Ordinary event)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (represented : Represents callbacks before.rows)
    (source : ∀ work, before.pending = some work →
      Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source)
    (name : A) (prior : (Cordis.PaperInverseExecution.findRow before.rows name).isSome = true)
    (later : (Cordis.PaperInverseExecution.findRow after.rows name).isSome = true) :
    Cordis.PaperInverseExecution.rowField after.rows name (.keyword ":identity") =
      Cordis.PaperInverseExecution.rowField before.rows name (.keyword ":identity") := by
  cases ran with
  | insert inserted =>
    exact congrArg (·.bind fun row => Cordis.CoreRegistrySource.lookup row (.keyword ":identity"))
      (Cordis.PaperLiveTrace.insert_preserves_present inserted prior)
  | host ran =>
    cases ran with
    | prepare => rfl
    | retire retired =>
      exact (Cordis.PaperHostStep.Retirements.cons retired (.nil _)).field name (.keyword ":identity") (.inr (fun eq => (by decide : ":identity" ≠ ":retired") (Cordis.CoreRegistrySource.Atom.keyword.inj eq)))
    | @prune rows changed world actor pruned =>
      unfold Cordis.PaperHostStep.pruneActor at pruned
      obtain ⟨_, _, guard⟩ := Option.bind_eq_some_iff.mp pruned
      obtain ⟨enabled, _, result⟩ := Option.bind_eq_some_iff.mp guard
      by_cases removable : enabled.truthy = true
      · rw [if_pos removable] at result
        cases result
        have other : name ≠ actor := by
          intro same
          subst actor
          have absent : Cordis.PaperInverseExecution.findRow (rows.filter (fun pair => pair.1 != name)) name = none := by
            unfold Cordis.PaperInverseExecution.findRow
            rw [Option.map_eq_none_iff, List.find?_eq_none]
            intro pair member
            have distinct := (List.mem_filter.mp member).2
            simp_all
          simp [Snapshot.idle, absent] at later
        unfold Cordis.PaperInverseExecution.rowField Cordis.PaperInverseExecution.findRow
        simp only [Snapshot.idle]
        rw [List.find?_filter]
        have same : (fun pair : A × Cordis.RealmSource.Row α =>
            decide ((pair.1 != actor) = true ∧ (pair.1 == name) = true)) = fun pair => pair.1 == name := by
          funext pair
          by_cases selected : pair.1 = name <;> simp [selected, other]
        rw [same]
      · rw [if_neg removable] at result
        cases result
        rfl
    | @commit rows world work result committed =>
      cases result with
      | none => rfl
      | some result =>
        have unchanged (empty : work.prepared.edits = []) :
            Cordis.PaperInverseExecution.rowField result.state name (.keyword ":identity") =
              Cordis.PaperInverseExecution.rowField rows name (.keyword ":identity") := by
          have frame := Cordis.PaperCommitRows.executeCommitRows_frame rows work.prepared.edits
            work.actor work.prepared.action work.prepared.wanted ((work.prepared.undo.map Token.encode).getD (.scalar .nil))
            (work.prepared.next.getD (.scalar .nil)) (work.prepared.error.getD (.scalar .nil)) name ":identity"
            (by decide) committed
          simpa only [empty, List.foldl_nil] using frame
        have exitEmpty (exit : Cordis.PaperLiveLeave.Exit) (action : work.prepared.action = exit.action) :
            work.prepared.edits = [] :=
          exit_edits_empty work rfl saved exit action (source work rfl).1 (source work rfl).2
        cases action : work.prepared.action with
        | begin =>
          obtain ⟨_, _, _, _, _, _, exactWork, _⟩ := Cordis.PaperLiveBegin.prepared_begin
            host work.source work.actor Cordis.CoreRegistrySource.nil fresh work.world world (saved work rfl) action
          exact unchanged (congrArg Cordis.PaperStepExecution.Prepared.edits exactWork)
        | leave => exact unchanged (exitEmpty .leave action)
        | divert => exact unchanged (exitEmpty .abort action)
        | land => exact committed_forward_retains_identity work rfl saved races action ordinary result committed name prior
        | unload =>
          exact committed_unload_identities work rfl saved races action ordinary callbacks represented result committed name

/-- A raw retained interval preserves the opaque identity from its opening
cut. The proof uses actual scheduler events and permits stale cleanup. -/
theorem retained_identity {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)} {name : A}
    (retained : Cordis.PaperLiveTrace.Retained host fresh name before events after)
    (ordinary : ∀ event ∈ events, Ordinary event)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (inputs : ∀ middle following seen event rest, events = seen ++ event :: rest →
      Cordis.PaperLiveHistory.History host fresh before seen middle →
      Cordis.PaperLiveHistory.Event host fresh middle event following →
      Represents callbacks middle.rows ∧ ∀ work, middle.pending = some work →
        Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source) :
    Cordis.PaperInverseExecution.rowField after.rows name (.keyword ":identity") =
      Cordis.PaperInverseExecution.rowField before.rows name (.keyword ":identity") := by
  induction retained with
  | nil => rfl
  | @cons before middle after event rest present ran tail ih =>
    obtain ⟨rep, source⟩ := inputs before middle [] event rest rfl (.nil _) ran
    have later : (Cordis.PaperInverseExecution.findRow middle.rows name).isSome = true := by
      cases tail <;> assumption
    have first := retained_event_identity ran (ordinary _ List.mem_cons_self) saved races rep source name present later
    have next : Cordis.PaperHostTrace.SavedPreparation host fresh middle ∧
        Cordis.PaperHostTrace.PendingRetirements middle := by
      cases ran with
      | insert => simp [Cordis.PaperHostTrace.SavedPreparation, Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle]
      | host event => exact ⟨event.savedPreparation saved, event.pendingRetirements races⟩
    have restIdentity := ih (fun e member => ordinary e (List.mem_cons_of_mem _ member)) next.1 next.2
      (fun atCut following seen head suffix split earlier acted =>
        inputs atCut following (event :: seen) head suffix (congrArg (event :: ·) split) (.cons ran earlier) acted)
    exact restIdentity.trans first

/-- The raw child identity survives installation and the lifecycle bracket
of the commit that captured it. -/
theorem committed_child_identity {host : Cordis.PaperStepExecution.Host α World}
    {fresh : D} {before : Snapshot α World} (work : Cordis.PaperHostTrace.Pending α World)
    (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (lands : work.prepared.action = .land) (ordinary : work.prepared.error = none)
    (child : A) (token : D) (captured : work.prepared.undo = some (.retire child token))
    (result : Committed (Cordis.RealmSource.Rows α) D)
    (committed : commitPrepared before.rows work.actor work.prepared = some (some result)) :
    Cordis.PaperInverseExecution.rowField result.state child (.keyword ":identity") = some token := by
  obtain ⟨row, replayed, found, ran, prepared, clean⟩ :=
    Cordis.PaperLiveLanding.saved_land_input host fresh before work pending saved lands ordinary
  have undo : replayed.undo = some (.retire child token) := by
    rw [prepared] at captured
    exact captured
  obtain ⟨declaration, _, _, _, edits⟩ :=
    retirement_capture_allocation host.forward _ _ child row fresh _ token _ _ replayed found ran undo clean
  have patches : work.prepared.edits = (Cordis.PaperIterationExecution.childEdit work.actor child declaration token).edits := by
    rw [prepared]
    exact edits
  exact child_edit_commits_identity before.rows work.actor child work.prepared declaration token patches result committed

/-- The accepted record itself witnesses the committed identity field.
This applies whether the parent finished, continued, or diverted after
its landing. -/
theorem AcceptedRecords.retirement_identity_at_commit
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh before events steps after)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (ordinary : ∀ event ∈ events, Ordinary event)
    (step : RecordedStep α World) (member : step ∈ steps) (child : A) (token : D)
    (captured : Cordis.PaperLiveTrace.CapturesToken step.source step.target.actor (.retire child token)) :
    Cordis.PaperInverseExecution.rowField step.after.rows child (.keyword ":identity") = some token := by
  obtain ⟨seen, ran, _, prepared, _⟩ := history.source_event saved races step member
  obtain ⟨raw, result, event, land, retired⟩ := captured
  have clean : Ordinary (.host (.commit step.target.actor raw (some result))) := event ▸ ordinary _ seen
  have recorded : Cordis.PaperLiveHistory.Event host fresh step.before
      (.host (.commit step.target.actor raw (some result))) step.after := event ▸ ran
  rcases step with ⟨prior, following, source, ⟨rule, actor⟩⟩
  change Cordis.PaperLiveHistory.Event host fresh prior (.host (.commit actor raw (some result))) following at recorded
  change Cordis.PaperHostTrace.SavedPreparation host fresh prior at prepared
  change Cordis.PaperInverseExecution.rowField following.rows child (.keyword ":identity") = some token
  cases recorded with
  | host ran =>
    cases ran with
    | @commit rows world work result committed =>
      exact committed_child_identity work rfl prepared land clean child token retired result committed

/-- Continuous presence preserves the identity field of the original row,
including an absent field at a root birth. -/
theorem AcceptedRecords.retained_identity_at_record {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)} (history : AcceptedRecords host fresh before events steps after)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (ordinary : ∀ event ∈ events, Ordinary event)
    (inputs : ∀ middle following seen event rest, events = seen ++ event :: rest →
      Cordis.PaperLiveHistory.History host fresh before seen middle →
      Cordis.PaperLiveHistory.Event host fresh middle event following →
      Represents callbacks middle.rows ∧ ∀ work, middle.pending = some work →
        Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source)
    (birth : Nat) (bounded : birth < steps.length) (child : A)
    (born : (Cordis.PaperInverseExecution.findRow steps[birth].after.rows child).isSome = true)
    (endpoint : (Cordis.PaperInverseExecution.findRow after.rows child).isSome = true)
    (survives : ∀ record ∈ steps.drop (birth + 1),
      (Cordis.PaperInverseExecution.findRow record.after.rows child).isSome = true) :
    Cordis.PaperInverseExecution.rowField after.rows child (.keyword ":identity") = Cordis.PaperInverseExecution.rowField steps[birth].after.rows child (.keyword ":identity") := by
  obtain ⟨earlier, remaining, joined, through, suffix⟩ := history.after_record birth bounded
  have retained := suffix.retained_name child
    (fun event member => ordinary event (by rw [joined]; exact List.mem_append_right _ (List.mem_cons_of_mem _ member)))
    born endpoint survives
  have throughSaved {start ending : Snapshot α World} {prefixEvents}
      (ran : Cordis.PaperLiveHistory.History host fresh start prefixEvents ending)
      (prep : Cordis.PaperHostTrace.SavedPreparation host fresh start)
      (retired : Cordis.PaperHostTrace.PendingRetirements start) :
      Cordis.PaperHostTrace.SavedPreparation host fresh ending ∧ Cordis.PaperHostTrace.PendingRetirements ending := by
    induction ran with
    | nil => exact ⟨prep, retired⟩
    | cons event _ ih =>
      cases event with
      | insert =>
        exact ih (by simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle])
          (by simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle])
      | host ran => exact ih (ran.savedPreparation prep) (ran.pendingRetirements retired)
  obtain ⟨openSaved, openRaces⟩ := throughSaved through saved races
  have same := retained_identity retained
    (fun event member => ordinary event (by rw [joined]; exact List.mem_append_right _ (List.mem_cons_of_mem _ member)))
    openSaved openRaces (by
      intro middle following seen event rest split ran acted
      have joined' : events = (earlier ++ [steps[birth].source] ++ seen) ++ event :: rest := by
        rw [joined, split]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact inputs middle following _ event rest joined' (through.append ran) acted)
  exact same

/-- A retirement's committed identity is still the live identity at the
end of an ordinary history whenever the accepted suffix retains its name. -/
theorem AcceptedRecords.current_identity_of_retained_birth {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)} (history : AcceptedRecords host fresh before events steps after)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (ordinary : ∀ event ∈ events, Ordinary event)
    (inputs : ∀ middle following seen event rest, events = seen ++ event :: rest →
      Cordis.PaperLiveHistory.History host fresh before seen middle →
      Cordis.PaperLiveHistory.Event host fresh middle event following →
      Represents callbacks middle.rows ∧ ∀ work, middle.pending = some work →
        Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source)
    (birth : Nat) (bounded : birth < steps.length) (child : A) (token : D)
    (captured : Cordis.PaperLiveTrace.CapturesToken steps[birth].source steps[birth].target.actor
      (.retire child token))
    (endpoint : (Cordis.PaperInverseExecution.findRow after.rows child).isSome = true)
    (survives : ∀ record ∈ steps.drop (birth + 1),
      (Cordis.PaperInverseExecution.findRow record.after.rows child).isSome = true) :
    Cordis.PaperInverseExecution.rowField after.rows child (.keyword ":identity") = some token := by
  have origin := history.retirement_identity_at_commit saved races ordinary steps[birth] (List.getElem_mem bounded)
    child token captured
  have born : (Cordis.PaperInverseExecution.findRow steps[birth].after.rows child).isSome = true := by
    cases found : Cordis.PaperInverseExecution.findRow steps[birth].after.rows child with
    | none => simp [Cordis.PaperInverseExecution.rowField, found] at origin
    | some => rfl
  exact (history.retained_identity_at_record saved races ordinary inputs birth bounded child born endpoint
    survives).trans origin

/-- The paper birth stamp selects an accepted event index and forces
continuous presence from shortly after that event through the current cut.
The live identity field agrees with that cut, including a root's absent
identity field. -/
theorem AcceptedRecords.current_identity_at_stamp {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D} {world : World}
    {after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh (.idle [] world) events steps after)
    (ordinary : ∀ event ∈ events, Ordinary event)
    (inputs : ∀ middle following seen event rest, events = seen ++ event :: rest →
      Cordis.PaperLiveHistory.History host fresh (.idle [] world) seen middle →
      Cordis.PaperLiveHistory.Event host fresh middle event following →
      Represents callbacks middle.rows ∧ ∀ work, middle.pending = some work →
        Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source)
    {paper : LivePaperProgram} (trace : GuardedHistory.Trace paper steps.length)
    (full : Nat → Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (states : ∀ t, t ≤ steps.length → trace.state t = registry (full t))
    (endpoint : Cordis.PaperAccumulator.normalize (full steps.length) = decode callbacks after.rows)
    (cuts : ∀ t (_ : t < steps.length),
      Cordis.PaperAccumulator.normalize (full (t + 1)) = decode callbacks steps[t].after.rows)
    (child : A) (stamp : Nat) (current : (trace.notes steps.length).1 child = some stamp) :
    ∃ (t : Nat) (bounded : t < steps.length), stamp = t + 1 ∧
      trace.state t child = none ∧
      Cordis.PaperInverseExecution.rowField after.rows child (.keyword ":identity") =
        Cordis.PaperInverseExecution.rowField steps[t].after.rows child (.keyword ":identity") := by
  rw [trace.notes_eq steps.length (Nat.le_refl _)] at current
  change Incarnation.birthAt trace.state child steps.length = some stamp at current
  have residency := Incarnation.resident_of_birthAt current
  have positive : 0 < stamp := by
    by_cases zero : stamp = 0
    · have present := residency.present 0 (by omega) (Nat.zero_le _)
      exact False.elim (present (by rw [trace.start]))
    · omega
  let t := stamp - 1
  have within : t < steps.length := by
    have ordered := residency.ordered
    omega
  have birth : stamp = t + 1 := by omega
  have rawPresent {i : Nat} (bounded : i ≤ steps.length) (later : stamp ≤ i)
      (rows : Cordis.RealmSource.Rows α) (visible : Cordis.PaperAccumulator.normalize (full i) = decode callbacks rows) :
      (Cordis.PaperInverseExecution.findRow rows child).isSome = true := by
    have present := residency.present i later bounded
    rw [states i bounded] at present
    cases raw : Cordis.PaperInverseExecution.findRow rows child with
    | some => rfl
    | none =>
      have absent : Cordis.PaperAccumulator.normalize (full i) child = none := by
        rw [visible]
        simp [Cordis.PaperLiveRegistry.decode, raw]
      have fullAbsent : full i child = none := by
        simpa [Cordis.PaperAccumulator.normalize] using absent
      exact False.elim (present (by simp [fullAbsent]))
  have absent : trace.state t child = none := by
    rcases residency.boundary with zero | missing
    · omega
    · exact missing
  refine ⟨t, within, birth, absent, ?_⟩
  apply history.retained_identity_at_record
    (by simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle])
    (by simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle])
    ordinary inputs t within child
  · exact rawPresent (Nat.succ_le_of_lt within) (by omega) _ (cuts t within)
  · exact rawPresent (Nat.le_refl _) residency.ordered _ endpoint
  · intro record member
    obtain ⟨offset, found, rfl⟩ := List.mem_iff_getElem.mp member
    have inside : t + 1 + offset < steps.length := by
      rw [List.length_drop] at found
      omega
    rw [List.getElem_drop]
    apply rawPresent (Nat.succ_le_of_lt inside) (by omega)
    exact cuts (t + 1 + offset) inside

omit [DecidableEq α] in
private theorem label_not_insertion (tag : Cordis.CoreSource.Value D) :
    Cordis.PaperLiveTrace.label tag ≠ some .insert := by
  unfold Cordis.PaperLiveTrace.label
  split <;> decide

private theorem source_of_insertion {before after : Cordis.RealmSource.Rows α}
    {event : Cordis.PaperLiveHistory.Label α} {name : A}
    (projection : Cordis.PaperLiveTrace.Projects before after event (some ⟨.insert, name⟩)) :
    ∃ declaration, event = .insert name declaration := by
  cases event with
  | insert actor declaration =>
    have same : name = actor := by simpa [Cordis.PaperLiveTrace.Projects] using projection
    exact ⟨declaration, by rw [same]⟩
  | host event =>
    cases event with
    | prepare => simp [Cordis.PaperLiveTrace.Projects] at projection
    | retire actor =>
      by_cases found : (Cordis.PaperInverseExecution.findRow before actor).isSome <;>
        simp [Cordis.PaperLiveTrace.Projects, found] at projection
    | prune actor =>
      by_cases found : (Cordis.PaperInverseExecution.findRow after actor).isSome <;>
        simp [Cordis.PaperLiveTrace.Projects, found] at projection
    | commit actor prepared result =>
      cases result with
      | none => simp [Cordis.PaperLiveTrace.Projects] at projection
      | some result =>
        cases label : Cordis.PaperLiveTrace.label result.rule with
        | none => simp [Cordis.PaperLiveTrace.Projects, label] at projection
        | some rule =>
          have same : Cordis.Labeled.Rule.insert = rule := by
            simpa [Cordis.PaperLiveTrace.Projects, label] using
              congrArg (Option.map Cordis.PaperTraceEquations.StepLabel.rule) projection
          subst rule
          exact False.elim (label_not_insertion result.rule label)

private theorem accepted_insertion {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {name : A} {declaration : Cordis.PaperInsertionCorrespondence.Declaration α}
    (ran : Cordis.PaperLiveHistory.Event host fresh before (.insert name declaration) after) :
    Cordis.PaperLiveHistory.insertRoot before.rows name declaration = some after.rows := by
  cases ran with
  | insert accepted => exact accepted

/-- Interpret the accepted orchestration rules directly on the source
rows. No primitive callback or cleanup interpretation is required. -/
theorem accepted_command_step {model : Model} {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    (step : RecordedStep α World)
    (ran : Cordis.PaperLiveHistory.Event host fresh step.before step.source step.after)
    (projects : Cordis.PaperLiveTrace.Projects step.before.rows step.after.rows step.source (some step.target))
    (represented : Represents callbacks step.before.rows)
    (command : step.target.rule = .insert ∨ step.target.rule = .retire ∨ step.target.rule = .remove) :
    Represents callbacks step.after.rows ∧
      Cordis.PaperTotal.Labeled.Step model step.target.rule step.target.actor
        (decode callbacks step.before.rows) (decode callbacks step.after.rows) := by
  rcases step with ⟨before, after, event, target⟩
  change target.rule = .insert ∨ target.rule = .retire ∨ target.rule = .remove at command
  cases ran with
  | @insert rows changed world actor declaration inserted =>
    have selected : target = ⟨.insert, actor⟩ := Option.some.inj projects
    subst target
    obtain ⟨visible, taken⟩ := Cordis.PaperLiveRoot.insert_step model callbacks rows changed actor declaration
      represented inserted
    exact ⟨visible, taken⟩
  | host ran =>
    cases ran with
    | prepare => cases projects
    | @commit rows world work result committed =>
      cases result with
      | none => cases projects
      | some result =>
        cases label : Cordis.PaperLiveTrace.label result.rule with
        | none => simp [Cordis.PaperLiveTrace.Projects, label] at projects
        | some rule =>
          have selected : target = ⟨rule, work.actor⟩ := by
            simpa [Cordis.PaperLiveTrace.Projects, label] using projects
          subst target
          have allowed : rule ≠ .insert ∧ rule ≠ .retire ∧ rule ≠ .remove := by
            unfold Cordis.PaperLiveTrace.label at label
            split at label <;> cases label <;> decide
          rcases command with same | same | same
          · exact False.elim (allowed.1 same)
          · exact False.elim (allowed.2.1 same)
          · exact False.elim (allowed.2.2 same)
    | @retire rows changed world pending actor retired =>
      by_cases present : (Cordis.PaperInverseExecution.findRow rows actor).isSome = true
      · have selected : target = ⟨.retire, actor⟩ := by
          simpa [Cordis.PaperLiveTrace.Projects, present] using projects
        subst target
        exact ⟨(Cordis.PaperLiveRegistry.retire callbacks rows changed actor represented retired).1,
          Cordis.PaperLiveRegistry.retire_step model callbacks rows changed actor
            represented present retired⟩
      · simp [Cordis.PaperLiveTrace.Projects, present] at projects
    | @prune rows changed world actor pruned =>
      by_cases present : (Cordis.PaperInverseExecution.findRow changed actor).isSome = true
      · simp [Cordis.PaperLiveTrace.Projects, present] at projects
      · have selected : target = ⟨.remove, actor⟩ := by
          simpa [Cordis.PaperLiveTrace.Projects, Snapshot.idle, present] using projects
        subst target
        obtain ⟨visible, same | taken⟩ := Cordis.PaperLiveRegistry.prune model callbacks rows changed actor
          represented pruned
        · subst changed
          unfold Cordis.PaperHostStep.pruneActor at pruned
          obtain ⟨row, found, _⟩ := Option.bind_eq_some_iff.mp pruned
          simp [found] at present
        · exact ⟨visible, taken⟩

/-- An accepted lifecycle record comes from committing the pending
preparation. The record labels the returned rule, and its output rows
are the returned commit state. -/
theorem accepted_lifecycle_commit {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    (step : RecordedStep α World)
    (ran : Cordis.PaperLiveHistory.Event host fresh step.before step.source step.after)
    (projects : Cordis.PaperLiveTrace.Projects step.before.rows step.after.rows step.source (some step.target))
    (lifecycle : ¬ (step.target.rule = .insert ∨ step.target.rule = .retire ∨ step.target.rule = .remove)) :
    ∃ work result, step.before.pending = some work ∧
      step.source = .host (.commit work.actor work.prepared (some result)) ∧
      step.target.actor = work.actor ∧
      Cordis.PaperLiveTrace.label result.rule = some step.target.rule ∧
      commitPrepared step.before.rows work.actor work.prepared = some (some result) ∧
      step.after.rows = result.state := by
  rcases step with ⟨before, after, event, target⟩
  change ¬ (target.rule = .insert ∨ target.rule = .retire ∨ target.rule = .remove) at lifecycle
  cases ran with
  | @insert rows changed world actor declaration inserted =>
    have selected : target = ⟨.insert, actor⟩ := Option.some.inj projects
    subst target
    exact False.elim (lifecycle (Or.inl rfl))
  | host ran =>
    cases ran with
    | prepare => cases projects
    | @retire rows changed world pending actor retired =>
      by_cases present : (Cordis.PaperInverseExecution.findRow rows actor).isSome = true
      · have selected : target = ⟨.retire, actor⟩ := by
          simpa [Cordis.PaperLiveTrace.Projects, present] using projects
        subst target
        exact False.elim (lifecycle (Or.inr (Or.inl rfl)))
      · simp [Cordis.PaperLiveTrace.Projects, present] at projects
    | @prune rows changed world actor pruned =>
      by_cases present : (Cordis.PaperInverseExecution.findRow changed actor).isSome = true
      · simp [Cordis.PaperLiveTrace.Projects, present] at projects
      · have selected : target = ⟨.remove, actor⟩ := by
          simpa [Cordis.PaperLiveTrace.Projects, Snapshot.idle, present] using projects
        subst target
        exact False.elim (lifecycle (Or.inr (Or.inr rfl)))
    | @commit rows world work result committed =>
      cases result with
      | none => cases projects
      | some result =>
        cases returned : Cordis.PaperLiveTrace.label result.rule with
        | none => simp [Cordis.PaperLiveTrace.Projects, returned] at projects
        | some rule =>
          have selected : target = ⟨rule, work.actor⟩ := by
            simpa [Cordis.PaperLiveTrace.Projects, returned] using projects
          subst target
          exact ⟨work, result, rfl, rfl, rfl, returned, committed, rfl⟩

/-- The accepted record of a child-producing landing carries the same
retirement token as the row installed at the new name. -/
theorem AcceptedRecords.child_birth_records
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    {before after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)} (history : AcceptedRecords host fresh before events steps after)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (ordinary : ∀ event ∈ events, Ordinary event)
    (step : RecordedStep α World) (member : step ∈ steps)
    (lifecycle : ¬ (step.target.rule = .insert ∨ step.target.rule = .retire ∨ step.target.rule = .remove))
    (lands : ∀ work, step.before.pending = some work → work.prepared.action = .land)
    (child : A) (absent : Cordis.PaperInverseExecution.findRow step.before.rows child = none)
    (present : (Cordis.PaperInverseExecution.findRow step.after.rows child).isSome = true) :
    ∃ token, Cordis.PaperLiveTrace.CapturesToken step.source step.target.actor (.retire child token) ∧
      Cordis.PaperInverseExecution.rowField step.after.rows child (.keyword ":identity") = some token := by
  obtain ⟨seen, ran, projects, prepared, retired⟩ := history.source_event saved races step member
  obtain ⟨work, result, pending, source, acting, _, committed, output⟩ :=
    accepted_lifecycle_commit step ran projects lifecycle
  have clean : work.prepared.error = none := by simpa only [source] using ordinary _ seen
  have land := lands work pending
  obtain ⟨_, identity, captured, _, installed⟩ :=
    committed_forward_birth_identity work pending prepared retired land clean result committed child absent
      (by simpa only [output] using present)
  exact ⟨identity, ⟨work.prepared, result, by simpa only [acting] using source, land, captured⟩,
    output.symm ▸ installed⟩

/-- Apart from an external insertion, a guarded step can create a row
only through a landing. An external insertion creates its acting row. -/
private theorem guarded_foreign_birth_rule {paper : LivePaperProgram} {last : Nat}
    (trace : GuardedHistory.Trace paper last) {t : Nat} (bounded : t < last)
    (child : A) (absent : trace.state t child = none)
    (born : trace.state (t + 1) child ≠ none) (foreign : trace.actor t ≠ child) :
    trace.rule t = .iter ∨ trace.rule t = .finish ∨ trace.rule t = .divert := by
  rcases GuardedHistory.transition_cases (trace.step t bounded).1 with native | ⟨actor, selected, cleanup⟩
  · change PaperCordis.Labeled.Step paper (trace.rule t) (trace.actor t) (trace.state t) (trace.state (t + 1)) at native
    generalize ruleEq : trace.rule t = rule at native ⊢
    generalize actorEq : trace.actor t = acting at native foreign
    generalize beforeEq : trace.state t = before at native absent
    generalize afterEq : trace.state (t + 1) = after at native born
    cases native with
    | insert =>
      exact False.elim (born (by simp [PaperCordis.Calculus.put, Ne.symm foreign, absent]))
    | retire =>
      exact False.elim (born (by simp [PaperCordis.Calculus.retire, PaperCordis.Calculus.modify, absent]))
    | remove =>
      exact False.elim (born (by simp [PaperCordis.Calculus.erase, Ne.symm foreign, absent]))
    | begin | leave =>
      exact False.elim (born (by simp [PaperCordis.Calculus.mark, PaperCordis.Calculus.modify, absent]))
    | iter => exact Or.inl rfl
    | finish => exact Or.inr (Or.inl rfl)
    | divert => exact Or.inr (Or.inr rfl)
    | unload before actor row stack view found phase free =>
      apply False.elim
      apply born
      have gone := PaperCordis.EntangledApplications.discharge_preserves_absence stack before child absent
      simp [PaperCordis.Calculus.mark, PaperCordis.Calculus.modify, gone]
  · obtain ⟨_, _, _, _, _, after⟩ := cleanup
    have gone := (IncarnationReplay.replay_presence (trace.notes t).1 ((trace.notes t).2 actor) (trace.state t) child).mpr absent
    exact False.elim (born (by rw [after]; simp [PaperCordis.Calculus.mark, PaperCordis.Calculus.modify, gone]))

/-- Follow a stamped retirement in the guarded stack back to its child
birth. The accepted record, rather than a lookup of the name at the unload
cut, determines the opaque token. -/
theorem AcceptedRecords.stamped_retirement_origin {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D} {world : World}
    {after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh (.idle [] world) events steps after)
    (ordinary : ∀ event ∈ events, Ordinary event)
    {paper : LivePaperProgram} (trace : GuardedHistory.Trace paper steps.length)
    (full : Nat → Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (states : ∀ t, t ≤ steps.length → trace.state t = registry (full t))
    (cuts : ∀ t (_ : t < steps.length),
      Cordis.PaperAccumulator.normalize (full t) = decode callbacks steps[t].before.rows ∧
      Cordis.PaperAccumulator.normalize (full (t + 1)) = decode callbacks steps[t].after.rows ∧
      trace.actor t = steps[t].target.actor ∧ trace.rule t = ruleLabel steps[t].target.rule)
    (represented : ∀ record ∈ steps, Represents callbacks record.before.rows)
    (abortSource : ∀ record ∈ steps, ∀ work, record.before.pending = some work →
      work.prepared.action = .divert → Represents callbacks work.source ∧
        (∀ pair ∈ work.source, pair.1 ≠ .nil))
    (actor child : A) (capture : BirthCapture)
    (recorded : capture ∈ (trace.notes steps.length).2 actor)
    (retirement : capture.token = .retire child) :
    ∃ (t : Nat) (bounded : t < steps.length) (token : D),
      capture.index = t + 1 ∧ steps[t].target.actor = actor ∧
      Cordis.PaperLiveTrace.CapturesToken steps[t].source actor (.retire child token) ∧
      Cordis.PaperInverseExecution.rowField steps[t].after.rows child (.keyword ":identity") = some token := by
  obtain ⟨_, t, bounded, stamp, acting, middle, code, next, landed, _, presence⟩ :=
    trace.capture_origin steps.length (Nat.le_refl _) actor capture recorded
  have newChild : trace.state t child = none ∧ trace.state (t + 1) child ≠ none ∧ actor ≠ child := by
    rw [retirement] at landed
    cases landed with
    | instantiate _ _ _ component child _ ready =>
      refine ⟨ready.1, ?_, ?_⟩
      · intro absent
        have impossible := (presence child).mp absent
        simp [PaperCordis.Calculus.put_self] at impossible
      · intro same
        exact ready.2.1 actor rfl (same.symm ▸ ready.1)
  have first := (cuts t bounded).1
  have second := (cuts t bounded).2.1
  have rawAbsent : Cordis.PaperInverseExecution.findRow steps[t].before.rows child = none := by
    have sourceAbsent := (registry_absent (full t) child).mp ((congrFun (states t (Nat.le_of_lt bounded)) child).symm.trans newChild.1)
    have decoded : decode callbacks steps[t].before.rows child = none := by
      rw [← first]
      simp [Cordis.PaperAccumulator.normalize, sourceAbsent]
    cases found : Cordis.PaperInverseExecution.findRow steps[t].before.rows child with
    | none => rfl
    | some row =>
      obtain ⟨_, interpreted⟩ := represented steps[t] (List.getElem_mem bounded) child row found
      simp [Cordis.PaperLiveRegistry.decode, found, interpreted] at decoded
  have rawPresent : (Cordis.PaperInverseExecution.findRow steps[t].after.rows child).isSome = true := by
    cases found : Cordis.PaperInverseExecution.findRow steps[t].after.rows child with
    | some => rfl
    | none =>
      have decoded : Cordis.PaperAccumulator.normalize (full (t + 1)) child = none := by
        rw [second]
        simp [Cordis.PaperLiveRegistry.decode, found]
      have absent : full (t + 1) child = none := by
        simpa [Cordis.PaperAccumulator.normalize] using decoded
      exact False.elim (newChild.2.1 (by simp [states (t + 1) bounded, absent]))
  have foreign : trace.actor t ≠ child := fun same => newChild.2.2 (acting.symm.trans same)
  have forward := guarded_foreign_birth_rule trace bounded child newChild.1 newChild.2.1 foreign
  rw [(cuts t bounded).2.2.2] at forward
  have lifecycle : ¬ (steps[t].target.rule = .insert ∨ steps[t].target.rule = .retire ∨
      steps[t].target.rule = .remove) := by
    rintro (eq | eq | eq) <;> simp [eq, ruleLabel] at forward
  have saved : Cordis.PaperHostTrace.SavedPreparation host fresh (.idle [] world) := by
    simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle]
  have races : Cordis.PaperHostTrace.PendingRetirements (.idle [] world : Snapshot α World) := by
    simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle]
  have member := List.getElem_mem bounded (l := steps)
  obtain ⟨seen, ran, projects, prepared, _⟩ := history.source_event saved races steps[t] member
  obtain ⟨actual, result, pending, event, _, label, committed, output⟩ :=
    accepted_lifecycle_commit steps[t] ran projects lifecycle
  have clean : actual.prepared.error = none := by simpa only [event] using ordinary _ seen
  have labels := ordinary_commit_labels _ _ _ _ clean committed
  have lands work (known : steps[t].before.pending = some work) : work.prepared.action = .land := by
    have identical := Option.some.inj (known.symm.trans pending)
    subst work
    cases action : actual.prepared.action
    · have tag := Option.some.inj (label.symm.trans (labels.2.1.mpr action))
      simp [tag, ruleLabel] at forward
    · rfl
    · obtain ⟨rep, named⟩ := abortSource steps[t] member actual pending action
      have unique := (history.unique_names (by simp [Snapshot.idle]) (by simp [Snapshot.idle])
        steps[t] member).2.2 actual pending
      have noEdits := exit_edits_empty actual pending prepared .abort action rep ⟨named, unique⟩
      have stillAbsent := Cordis.PaperCommitRows.executeCommitRows_preserves_absence steps[t].before.rows
        actual.prepared.edits actual.actor child actual.prepared.action actual.prepared.wanted
        ((actual.prepared.undo.map Token.encode).getD (.scalar .nil)) (actual.prepared.next.getD (.scalar .nil))
        (actual.prepared.error.getD (.scalar .nil)) (by simpa only [noEdits, List.foldl_nil] using rawAbsent) committed
      exact False.elim (by
        change Cordis.PaperInverseExecution.findRow result.state child = none at stillAbsent
        rw [output, stillAbsent] at rawPresent
        cases rawPresent)
    · have tag := Option.some.inj (label.symm.trans (labels.2.2.1.mpr action))
      simp [tag, ruleLabel] at forward
    · have tag := Option.some.inj (label.symm.trans (labels.2.2.2.mpr action))
      simp [tag, ruleLabel] at forward
  obtain ⟨token, captured, installed⟩ := history.child_birth_records
    (by simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle])
    (by simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle])
    ordinary steps[t] (List.getElem_mem bounded) lifecycle lands child rawAbsent rawPresent
  have sourceActor := (cuts t bounded).2.2.1.symm.trans acting
  exact ⟨t, bounded, token, stamp, sourceActor, sourceActor ▸ captured, installed⟩

omit [DecidableEq α] in
/-- Equal projections determine the pairs of a saved word by position. -/
private theorem paired_words_unique {left right : List (Token α × BirthCapture)}
    (raw : left.map Prod.fst = right.map Prod.fst)
    (stamped : left.map Prod.snd = right.map Prod.snd) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons first tail ih =>
    cases right with
    | nil => cases raw
    | cons second rest =>
      have head : first = second := Prod.ext (List.cons.inj raw).1 (List.cons.inj stamped).1
      rw [head, ih (List.cons.inj raw).2 (List.cons.inj stamped).2]

/-- Synchronized stack updates give positional source provenance. In the
push case the raw token is the one recorded by the accepted commit, and
the companion capture is stamped with the after-cut of that commit.
Removing Unit occurrences is accounted for before comparing the updates. -/
theorem paired_capture_provenance {paper : LivePaperProgram} {last : Nat} {steps : List (RecordedStep α World)}
    (trace : GuardedHistory.Trace paper last) (prefixBound : last ≤ steps.length) (raw : Nat → A → List (Token α))
    (initial : ∀ actor, raw 0 actor = [])
    (updates : ∀ t (bounded : t < last) actor,
      let before := withoutUnits ((trace.notes t).2 actor)
      let after := withoutUnits ((trace.notes (t + 1)).2 actor)
      (raw (t + 1) actor = [] ∧ after = []) ∨
      (raw (t + 1) actor = raw t actor ∧ after = before) ∨
      ∃ (token : Token α) (capture : BirthCapture),
        raw (t + 1) actor = token :: raw t actor ∧ after = capture :: before ∧
        capture.index = t + 1 ∧ (steps[t]'(Nat.lt_of_lt_of_le bounded prefixBound)).target.actor = actor ∧
        Cordis.PaperLiveTrace.CapturesToken (steps[t]'(Nat.lt_of_lt_of_le bounded prefixBound)).source actor token)
    (time : Nat) (bounded : time ≤ last) (actor : A)
    (paired : List (Token α × BirthCapture))
    (first : paired.map Prod.fst = raw time actor)
    (second : paired.map Prod.snd = withoutUnits ((trace.notes time).2 actor)) :
    ∀ pair ∈ paired, ∃ (t : Nat) (inside : t < steps.length),
      t < time ∧ pair.2.index = t + 1 ∧ steps[t].target.actor = actor ∧
      Cordis.PaperLiveTrace.CapturesToken steps[t].source actor pair.1 := by
  have build (time : Nat) (bounded : time ≤ last) :
      ∃ paired : List (Token α × BirthCapture),
        paired.map Prod.fst = raw time actor ∧
        paired.map Prod.snd = withoutUnits ((trace.notes time).2 actor) ∧
        ∀ pair ∈ paired, ∃ (t : Nat) (inside : t < steps.length),
          t < time ∧ pair.2.index = t + 1 ∧ steps[t].target.actor = actor ∧
          Cordis.PaperLiveTrace.CapturesToken steps[t].source actor pair.1 := by
    induction time with
    | zero => exact ⟨[], (initial actor).symm, by rw [trace.seed]; rfl, by simp⟩
    | succ time ih =>
      have inside : time < steps.length := by omega
      obtain ⟨older, rawOlder, stampedOlder, provenance⟩ := ih (by omega)
      have inherited pair (member : pair ∈ older) :
          ∃ (t : Nat) (inside : t < steps.length), t < time + 1 ∧ pair.2.index = t + 1 ∧
            steps[t].target.actor = actor ∧ Cordis.PaperLiveTrace.CapturesToken steps[t].source actor pair.1 := by
        obtain ⟨t, bounded, earlier, stamp, acting, captured⟩ := provenance pair member
        exact ⟨t, bounded, by omega, stamp, acting, captured⟩
      rcases updates time (by omega) actor with ⟨rawEmpty, stampedEmpty⟩ |
        ⟨rawSame, stampedSame⟩ | ⟨token, capture, rawPush, stampedPush, stamp, acting, captured⟩
      · exact ⟨[], rawEmpty.symm, stampedEmpty.symm, by simp⟩
      · exact ⟨older, rawOlder.trans rawSame.symm, stampedOlder.trans stampedSame.symm, inherited⟩
      · refine ⟨(token, capture) :: older, ?_, ?_, ?_⟩
        · rw [List.map_cons, rawOlder, rawPush]
        · rw [List.map_cons, stampedOlder, stampedPush]
        · intro pair member
          rcases List.mem_cons.mp member with rfl | earlier
          · exact ⟨time, inside, Nat.lt_succ_self _, stamp, acting, captured⟩
          · exact inherited pair earlier
  obtain ⟨actual, rawActual, stampedActual, origin⟩ := build time bounded
  have same := paired_words_unique (first.trans rawActual.symm) (second.trans stampedActual.symm)
  simpa only [same] using origin

/-- The runtime stack of a cut. Inactive and absent rows have no selected
saved word. A represented active, loading, or unloading row reads its
literal stack in order. -/
def rawSaved (rows : Cordis.RealmSource.Rows α) (actor : A) : List (Token α) :=
  ((Cordis.PaperInverseExecution.findRow rows actor).bind fun row =>
    (Cordis.PaperStepExecution.decodeEntry row).bind fun entry =>
      if entry.phase = ":inactive" then some []
      else Cordis.PaperInverseExecution.readStack row).getD []

/-- Decoding only maps the tokens in a selected raw stack, including at a
cut with no saved word. The map preserves list length and order. -/
theorem raw_saved_projects (callbacks : Callbacks α) (rows : Cordis.RealmSource.Rows α)
    (represented : Represents callbacks rows) (actor : A) :
    (rawSaved rows actor).map (inverse ∘ Cordis.PaperLiveRegistry.inverse callbacks) =
      PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks rows)) actor := by
  cases found : Cordis.PaperInverseExecution.findRow rows actor with
  | none => simp [rawSaved, found, PaperCordis.PartialReplayRegistry.saved, Cordis.PaperLiveRegistry.decode]
  | some row =>
    obtain ⟨visible, decoded⟩ := represented actor row found
    have atActor : decode callbacks rows actor = some visible := by
      simp [Cordis.PaperLiveRegistry.decode, found, decoded]
    rw [PaperCordis.PartialReplayRegistry.saved]
    simp only [registry_at, atActor, Option.map_some, Option.getD_some, fiber]
    unfold Cordis.PaperLiveRegistry.decodeFiber at decoded
    obtain ⟨entry, parsed, rest⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨selected, control, shape⟩ := Option.bind_eq_some_iff.mp rest
    cases shape
    unfold Cordis.PaperLiveRegistry.decodePhase at control
    simp only [rawSaved, found, Option.bind_some, parsed]
    split at control
    · rename_i inactive
      cases control
      simp [inactive, phase, PaperCordis.Calculus.Phase.accumulator]
    · rename_i phaseAt
      obtain ⟨stack, stored, rfl⟩ := Option.map_eq_some_iff.mp control
      simp [phaseAt, stored, phase, PaperCordis.Calculus.Phase.accumulator, List.map_map]
    · rename_i phaseAt
      obtain ⟨stack, stored, rfl⟩ := Option.map_eq_some_iff.mp control
      simp [phaseAt, stored, phase, PaperCordis.Calculus.Phase.accumulator, List.map_map]
    · rename_i phaseAt
      obtain ⟨stack, stored, rfl⟩ := Option.map_eq_some_iff.mp control
      simp [phaseAt, stored, phase, PaperCordis.Calculus.Phase.accumulator, List.map_map]
    · cases control

/-- A successful prepared landing reads the live actor's exact raw word,
including when that word is initially empty. -/
theorem forward_reads_raw_saved {host : Cordis.PaperStepExecution.Host α World}
    {fresh : D} {before : Snapshot α World} (callbacks : Callbacks α)
    (work : Cordis.PaperHostTrace.Pending α World) (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (lands : work.prepared.action = .land) (sourceRep : Represents callbacks work.source)
    (named : Cordis.PaperLiveTrace.Named work.source) (represented : Represents callbacks before.rows) :
    (Cordis.PaperInverseExecution.findRow before.rows work.actor).bind Cordis.PaperInverseExecution.readStack =
      some (rawSaved before.rows work.actor) := by
  obtain ⟨raw, found, phaseAt, _⟩ := Cordis.PaperLiveLandGuard.saved_land_input host fresh before work
    pending saved lands sourceRep named.1 named.2
  obtain ⟨_, race⟩ := races work pending
  obtain ⟨live, liveFound, fields⟩ := Cordis.PaperLiveLeave.retirements_actor race work.actor raw found
  have loading : Cordis.PaperLiveRegistry.read live ":phase" = .scalar (.keyword ":reloading") := by
    unfold Cordis.PaperLiveRegistry.read at phaseAt ⊢
    rw [fields ":phase" (by decide), phaseAt]
  obtain ⟨entry, stack, _, parsed, reload, stored, _, _⟩ :=
    Cordis.PaperLiveLanding.reloading_actor callbacks before.rows work.actor live represented liveFound loading
  simp [rawSaved, liveFound, parsed, reload, stored]

private theorem raw_saved_of_nonempty_read (callbacks : Callbacks α)
    (rows : Cordis.RealmSource.Rows α) (actor : A) (visible : Represents callbacks rows)
    (stack : List (Token α))
    (read : (Cordis.PaperInverseExecution.findRow rows actor).bind
      Cordis.PaperInverseExecution.readStack = some stack)
    (selected : PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks rows)) actor ≠ []) :
    rawSaved rows actor = stack := by
  obtain ⟨row, found, stored⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, decoded⟩ := visible actor row found
  obtain ⟨entry, parsed, _⟩ := Option.bind_eq_some_iff.mp decoded
  have nonempty : rawSaved rows actor ≠ [] := by
    intro none
    exact selected ((raw_saved_projects callbacks rows visible actor).symm.trans
      (by rw [none]; rfl))
  have active : entry.phase ≠ ":inactive" := by
    intro inactive
    exact nonempty (by simp [rawSaved, found, parsed, inactive])
  simp [rawSaved, found, parsed, active, stored]

/-- At a forward push, the selected raw word prepends the exact prepared
token. The nonempty decoded output ensures the runtime still selects the
saved word at that output phase. -/
theorem committed_forward_raw_push {host : Cordis.PaperStepExecution.Host α World}
    {fresh : D} {before : Snapshot α World} (callbacks : Callbacks α)
    (work : Cordis.PaperHostTrace.Pending α World) (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (lands : work.prepared.action = .land) (ordinary : work.prepared.error = none)
    (sourceRep : Represents callbacks work.source) (named : Cordis.PaperLiveTrace.Named work.source)
    (represented : Represents callbacks before.rows)
    (result : Committed (Cordis.RealmSource.Rows α) D)
    (committed : commitPrepared before.rows work.actor work.prepared = some (some result))
    (visible : Represents callbacks result.state)
    (token : Token α) (captured : work.prepared.undo = some token)
    (selected : PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks result.state)) work.actor ≠ []) :
    rawSaved result.state work.actor = token :: rawSaved before.rows work.actor := by
  have prior := forward_reads_raw_saved callbacks work pending saved races lands sourceRep named represented
  have pushed := committed_forward_stack work pending saved lands ordinary callbacks represented result committed _ prior
  rw [captured] at pushed
  exact raw_saved_of_nonempty_read callbacks result.state work.actor visible _
    (by simpa only [Cordis.PaperLiveLanding.words] using pushed) selected

/-- The raw and stamped pushes at a represented landing install the same
decoded token. The raw head is the prepared token, including its opaque
payload, while the stamped head comes from the guarded trace. -/
theorem committed_forward_synchronized_push {host : Cordis.PaperStepExecution.Host α World}
    {fresh : D} {before : Snapshot α World} (callbacks : Callbacks α)
    (work : Cordis.PaperHostTrace.Pending α World) (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (lands : work.prepared.action = .land) (ordinary : work.prepared.error = none)
    (sourceRep : Represents callbacks work.source) (named : Cordis.PaperLiveTrace.Named work.source)
    (represented : Represents callbacks before.rows)
    (result : Committed (Cordis.RealmSource.Rows α) D)
    (committed : commitPrepared before.rows work.actor work.prepared = some (some result))
    (visible : Represents callbacks result.state)
    (token : Token α) (captured : work.prepared.undo = some token)
    (head : BirthCapture) (tail : List BirthCapture)
    (aligned : (head :: tail).map IncarnationReplay.Capture.token =
      PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks result.state)) work.actor) :
    rawSaved result.state work.actor = token :: rawSaved before.rows work.actor ∧
      inverse (Cordis.PaperLiveRegistry.inverse callbacks token) = head.token := by
  have selected : PaperCordis.PartialReplayRegistry.saved
      (registry (decode callbacks result.state)) work.actor ≠ [] := by
    rw [← aligned, List.map_cons]
    exact List.cons_ne_nil _ _
  have push := committed_forward_raw_push callbacks work pending saved races lands ordinary sourceRep
    named represented result committed visible token captured selected
  have projected := (raw_saved_projects callbacks result.state visible work.actor).trans aligned.symm
  rw [push, List.map_cons, List.map_cons] at projected
  exact ⟨push, (List.cons.inj projected).1⟩

/-- Growth of the stamped word at an accepted landing identifies a concrete
capture event. A landing with no prepared inverse cannot grow that word. -/
theorem accepted_landing_capture {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    (callbacks : Callbacks α) (step : RecordedStep α World)
    (ran : Cordis.PaperLiveHistory.Event host fresh step.before step.source step.after)
    (projects : Cordis.PaperLiveTrace.Projects step.before.rows step.after.rows step.source (some step.target))
    (lifecycle : ¬ (step.target.rule = .insert ∨ step.target.rule = .retire ∨ step.target.rule = .remove))
    (ordinary : Ordinary step.source)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh step.before)
    (races : Cordis.PaperHostTrace.PendingRetirements step.before)
    (prior : Represents callbacks step.before.rows) (later : Represents callbacks step.after.rows)
    (prepared : ∀ work, step.before.pending = some work →
      work.prepared.action = .land ∧ Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source)
    (head : BirthCapture) (tail : List BirthCapture)
    (beforeAlign : tail.map IncarnationReplay.Capture.token =
      PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks step.before.rows)) step.target.actor)
    (afterAlign : (head :: tail).map IncarnationReplay.Capture.token =
      PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks step.after.rows)) step.target.actor) :
    ∃ token : Token α, Cordis.PaperLiveTrace.CapturesToken step.source step.target.actor token ∧
      rawSaved step.after.rows step.target.actor = token :: rawSaved step.before.rows step.target.actor ∧
      inverse (Cordis.PaperLiveRegistry.inverse callbacks token) = head.token := by
  obtain ⟨work, result, pending, event, acting, _, committed, output⟩ :=
    accepted_lifecycle_commit step ran projects lifecycle
  obtain ⟨land, sourceRep, named⟩ := prepared work pending
  rw [event] at ordinary
  rw [output] at later
  rw [acting, output] at afterAlign ⊢
  rw [acting] at beforeAlign
  cases undo : work.prepared.undo with
  | none =>
    have read := forward_reads_raw_saved callbacks work pending saved races land sourceRep named prior
    have stored := committed_forward_stack work pending saved land ordinary callbacks prior result committed _ read
    rw [undo] at stored
    have selected : PaperCordis.PartialReplayRegistry.saved
        (registry (decode callbacks result.state)) work.actor ≠ [] := by
      rw [← afterAlign, List.map_cons]
      exact List.cons_ne_nil _ _
    have same := raw_saved_of_nonempty_read callbacks result.state work.actor later _
      (by simpa only [Cordis.PaperLiveLanding.words] using stored) selected
    have impossible := afterAlign.trans ((raw_saved_projects callbacks result.state later work.actor).symm.trans
      ((congrArg (List.map (inverse ∘ Cordis.PaperLiveRegistry.inverse callbacks)) same).trans
        ((raw_saved_projects callbacks step.before.rows prior work.actor).trans beforeAlign.symm)))
    have lengths := congrArg List.length impossible
    simp at lengths
  | some token =>
    obtain ⟨push, decodedHead⟩ := committed_forward_synchronized_push callbacks work pending saved races land
      ordinary sourceRep named prior result committed later token undo head tail afterAlign
    exact ⟨token, ⟨work.prepared, result, event, land, undo⟩, push, decodedHead⟩

/-- If the logical stack is unchanged, equality of the literal
accumulator field preserves all raw tokens. The logical comparison
handles the case where that field is ignored on inactive rows. -/
private theorem raw_saved_stable_of_read (callbacks : Callbacks α)
    (before after : Cordis.RealmSource.Rows α) (actor : A)
    (prior : Represents callbacks before) (later : Represents callbacks after)
    (logical : PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks after)) actor =
      PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks before)) actor)
    (stored : rawSaved before actor ≠ [] → ∀ old new, Cordis.PaperInverseExecution.findRow before actor = some old →
      Cordis.PaperInverseExecution.findRow after actor = some new →
      Cordis.PaperInverseExecution.readStack new = Cordis.PaperInverseExecution.readStack old) :
    rawSaved after actor = rawSaved before actor := by
  have projection := (raw_saved_projects callbacks after later actor).trans
    (logical.trans (raw_saved_projects callbacks before prior actor).symm)
  by_cases empty : rawSaved before actor = []
  · rw [empty, List.map_nil] at projection
    exact (List.map_eq_nil_iff.mp projection).trans empty.symm
  · have nonempty : rawSaved after actor ≠ [] := by
      intro gone
      rw [gone, List.map_nil] at projection
      exact empty (List.map_eq_nil_iff.mp projection.symm)
    have read (rows : Cordis.RealmSource.Rows α) (kept : rawSaved rows actor ≠ []) :
        ∃ row, Cordis.PaperInverseExecution.findRow rows actor = some row ∧
          rawSaved rows actor = (Cordis.PaperInverseExecution.readStack row).getD [] := by
      cases found : Cordis.PaperInverseExecution.findRow rows actor with
      | none => exact False.elim (kept (by simp [rawSaved, found]))
      | some row =>
        cases parsed : Cordis.PaperStepExecution.decodeEntry row with
        | none => exact False.elim (kept (by simp [rawSaved, found, parsed]))
        | some entry =>
          by_cases inactive : entry.phase = ":inactive"
          · exact False.elim (kept (by simp [rawSaved, found, parsed, inactive]))
          · exact ⟨row, rfl, by simp [rawSaved, found, parsed, inactive]⟩
    obtain ⟨old, oldRow, oldRaw⟩ := read before empty
    obtain ⟨new, newRow, newRaw⟩ := read after nonempty
    rw [newRaw, oldRaw, stored empty old new oldRow newRow]

/-- Literal accumulator preservation suffices for raw stack preservation
when the logical stack does not change. -/
theorem raw_saved_stable_of_field (callbacks : Callbacks α)
    (before after : Cordis.RealmSource.Rows α) (actor : A)
    (prior : Represents callbacks before) (later : Represents callbacks after)
    (logical : PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks after)) actor =
      PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks before)) actor)
    (field : Cordis.PaperInverseExecution.rowField after actor (.keyword ":accumulator") =
      Cordis.PaperInverseExecution.rowField before actor (.keyword ":accumulator")) :
    rawSaved after actor = rawSaved before actor := by
  apply raw_saved_stable_of_read callbacks before after actor prior later logical
  intro _ old new oldRow newRow
  have stored : Cordis.CoreRegistrySource.lookup new (.keyword ":accumulator") =
      Cordis.CoreRegistrySource.lookup old (.keyword ":accumulator") := by
    simpa [Cordis.PaperInverseExecution.rowField, oldRow, newRow] using field
  unfold Cordis.PaperInverseExecution.readStack
  rw [stored]

/-- Begin, both identity exits, and a Unit landing preserve a stable
logical word as the same literal raw stack. -/
theorem committed_identity_stack_stable {host : Cordis.PaperStepExecution.Host α World}
    {fresh : D} {before : Snapshot α World} (callbacks : Callbacks α)
    (work : Cordis.PaperHostTrace.Pending α World)
    (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (ordinary : work.prepared.error = none)
    (sourceRep : Represents callbacks work.source) (named : Cordis.PaperLiveTrace.Named work.source)
    (prior : Represents callbacks before.rows)
    (result : Committed (Cordis.RealmSource.Rows α) D)
    (committed : commitPrepared before.rows work.actor work.prepared = some (some result))
    (later : Represents callbacks result.state)
    (keeps : work.prepared.action = .begin ∨ work.prepared.action = .leave ∨
      work.prepared.action = .divert ∨ (work.prepared.action = .land ∧ work.prepared.undo = none))
    (name : A)
    (stable : PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks result.state)) name =
      PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks before.rows)) name) :
    rawSaved result.state name = rawSaved before.rows name := by
  apply raw_saved_stable_of_read callbacks before.rows result.state name prior later stable
  intro nonempty old new oldRow newRow
  have alreadyPresent : (Cordis.PaperInverseExecution.findRow before.rows name).isSome = true := by simp [oldRow]
  have fromField (equal : Cordis.PaperInverseExecution.rowField result.state name (.keyword ":accumulator") =
      Cordis.PaperInverseExecution.rowField before.rows name (.keyword ":accumulator")) :
      Cordis.PaperInverseExecution.readStack new = Cordis.PaperInverseExecution.readStack old := by
    have field : Cordis.CoreRegistrySource.lookup new (.keyword ":accumulator") =
        Cordis.CoreRegistrySource.lookup old (.keyword ":accumulator") := by
      simpa [Cordis.PaperInverseExecution.rowField, oldRow, newRow] using equal
    unfold Cordis.PaperInverseExecution.readStack
    rw [field]
  have foreignEmpty (different : name ≠ work.actor) (empty : work.prepared.edits = []) :
      Cordis.PaperInverseExecution.readStack new = Cordis.PaperInverseExecution.readStack old := by
    have frame := Cordis.PaperCommitRows.executeCommitRows_foreign_row before.rows work.prepared.edits work.actor
      name work.prepared.action work.prepared.wanted ((work.prepared.undo.map Token.encode).getD (.scalar .nil))
      (work.prepared.next.getD (.scalar .nil)) (work.prepared.error.getD (.scalar .nil)) different committed
    have same : Cordis.PaperInverseExecution.findRow result.state name =
        Cordis.PaperInverseExecution.findRow before.rows name := by simpa only [empty, List.foldl_nil] using frame
    rw [oldRow, newRow] at same
    exact congrArg Cordis.PaperInverseExecution.readStack (Option.some.inj same)
  have exitStable (exit : Cordis.PaperLiveLeave.Exit) (action : work.prepared.action = exit.action) :
      Cordis.PaperInverseExecution.readStack new = Cordis.PaperInverseExecution.readStack old := by
    by_cases acting : name = work.actor
    · subst name
      have exactExit := exit_prepared_exact work pending saved exit action sourceRep named
      rw [exactExit] at committed
      have same := Cordis.PaperLiveLeave.commit_stack before.rows work.actor old exit oldRow committed
      simpa only [newRow, Option.bind_some] using same
    · exact foreignEmpty acting (exit_edits_empty work pending saved exit action sourceRep named)
  rcases keeps with begin | leave | abort | ⟨land, noToken⟩
  · obtain ⟨_, _, _, _, _, _, exactWork, _⟩ := Cordis.PaperLiveBegin.prepared_begin host work.source work.actor
      Cordis.CoreRegistrySource.nil fresh work.world before.world (saved work pending) begin
    have empty := congrArg Cordis.PaperStepExecution.Prepared.edits exactWork
    by_cases acting : name = work.actor
    · subst name
      have run := committed
      unfold commitPrepared at run
      rw [empty, begin] at run
      exact fromField (Cordis.PaperCommitRows.executeCommitRows_begin_accumulator _ _ _ _ _ _ run)
    · exact foreignEmpty acting empty
  · exact exitStable .leave leave
  · exact exitStable .abort abort
  · by_cases acting : name = work.actor
    · subst name
      cases stored : Cordis.PaperInverseExecution.readStack old with
      | none =>
        have cannot : rawSaved before.rows work.actor = [] := by
          unfold rawSaved
          rw [oldRow]
          cases parsed : Cordis.PaperStepExecution.decodeEntry old <;>
            simp [parsed, stored] <;> split <;> rfl
        exact False.elim (nonempty cannot)
      | some stack =>
        have push := committed_forward_stack work pending saved land ordinary callbacks prior result committed stack
          (by simp [oldRow, stored])
        simpa [newRow, stored, noToken, Cordis.PaperLiveLanding.words] using push
    · exact fromField (committed_forward_foreign_field work pending saved races land ordinary result committed
        name acting alreadyPresent (.keyword ":accumulator")
        (fun eq => (by decide : ":accumulator" ≠ ":table") (Cordis.CoreRegistrySource.Atom.keyword.inj eq)))

/-- A forward commit preserves the exact raw word wherever it preserves
the decoded word. A nonempty stable word at the acting row rules out a
prepared inverse. Other existing rows retain their accumulator field. -/
theorem committed_forward_stack_stable {host : Cordis.PaperStepExecution.Host α World}
    {fresh : D} {before : Snapshot α World} (callbacks : Callbacks α)
    (work : Cordis.PaperHostTrace.Pending α World) (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (land : work.prepared.action = .land) (ordinary : work.prepared.error = none)
    (sourceRep : Represents callbacks work.source) (named : Cordis.PaperLiveTrace.Named work.source)
    (prior : Represents callbacks before.rows)
    (result : Committed (Cordis.RealmSource.Rows α) D)
    (committed : commitPrepared before.rows work.actor work.prepared = some (some result))
    (later : Represents callbacks result.state) (name : A)
    (stable : PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks result.state)) name =
      PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks before.rows)) name) :
    rawSaved result.state name = rawSaved before.rows name := by
  by_cases acting : name = work.actor
  · subst name
    cases undo : work.prepared.undo with
    | none =>
      exact committed_identity_stack_stable callbacks work pending saved races ordinary sourceRep named
        prior result committed later (Or.inr (Or.inr (Or.inr ⟨land, undo⟩))) work.actor stable
    | some token =>
      by_cases empty : rawSaved before.rows work.actor = []
      · have projected := (raw_saved_projects callbacks result.state later work.actor).trans
          (stable.trans (raw_saved_projects callbacks before.rows prior work.actor).symm)
        rw [empty, List.map_nil] at projected
        exact (List.map_eq_nil_iff.mp projected).trans empty.symm
      · have nonempty : PaperCordis.PartialReplayRegistry.saved
            (registry (decode callbacks result.state)) work.actor ≠ [] := by
          rw [stable, ← raw_saved_projects callbacks before.rows prior work.actor]
          exact fun cleared => empty (List.map_eq_nil_iff.mp cleared)
        have push := committed_forward_raw_push callbacks work pending saved races land ordinary sourceRep named
          prior result committed later token undo nonempty
        have projected := (raw_saved_projects callbacks result.state later work.actor).trans
          (stable.trans (raw_saved_projects callbacks before.rows prior work.actor).symm)
        rw [push, List.map_cons] at projected
        have lengths := congrArg List.length projected
        simp at lengths
  · apply raw_saved_stable_of_read callbacks before.rows result.state name prior later stable
    intro _ old new oldRow newRow
    have field := committed_forward_foreign_field work pending saved races land ordinary result committed
      name acting (by simp [oldRow]) (.keyword ":accumulator")
      (fun eq => (by decide : ":accumulator" ≠ ":table") (Cordis.CoreRegistrySource.Atom.keyword.inj eq))
    have stored : Cordis.CoreRegistrySource.lookup new (.keyword ":accumulator") =
        Cordis.CoreRegistrySource.lookup old (.keyword ":accumulator") := by
      simpa [Cordis.PaperInverseExecution.rowField, oldRow, newRow] using field
    unfold Cordis.PaperInverseExecution.readStack
    rw [stored]

/-- Accepted orchestration commands preserve exact saved tokens wherever
the decoded word is stable. A nonempty stable word has a row on both
sides, so insertion and pruning preserve its existing accumulator. -/
theorem accepted_command_stack_stable {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    (callbacks : Callbacks α) (step : RecordedStep α World)
    (ran : Cordis.PaperLiveHistory.Event host fresh step.before step.source step.after)
    (projects : Cordis.PaperLiveTrace.Projects step.before.rows step.after.rows step.source (some step.target))
    (command : step.target.rule = .insert ∨ step.target.rule = .retire ∨ step.target.rule = .remove)
    (prior : Represents callbacks step.before.rows) (later : Represents callbacks step.after.rows)
    (name : A)
    (logical : PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks step.after.rows)) name =
      PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks step.before.rows)) name) :
    rawSaved step.after.rows name = rawSaved step.before.rows name := by
  apply raw_saved_stable_of_read callbacks _ _ name prior later logical
  intro _ old new oldRow newRow
  rcases step with ⟨before, after, event, target⟩
  change target.rule = .insert ∨ target.rule = .retire ∨ target.rule = .remove at command
  cases ran with
  | insert inserted =>
    have same := Cordis.PaperLiveTrace.insert_preserves_present inserted (by simp [oldRow] :
      (Cordis.PaperInverseExecution.findRow _ name).isSome = true)
    rw [oldRow, newRow] at same
    exact congrArg Cordis.PaperInverseExecution.readStack (Option.some.inj same)
  | host ran =>
    cases ran with
    | prepare => cases projects
    | retire retired =>
      have same := (Cordis.PaperHostStep.Retirements.cons retired (.nil _)).field name (.keyword ":accumulator")
        (.inr (fun eq => (by decide : ":accumulator" ≠ ":retired") (Cordis.CoreRegistrySource.Atom.keyword.inj eq)))
      simp only [Cordis.PaperInverseExecution.rowField, oldRow, newRow, Option.bind_some] at same
      unfold Cordis.PaperInverseExecution.readStack
      rw [same]
    | @prune rows changed world actor pruned =>
      unfold Cordis.PaperHostStep.pruneActor at pruned
      obtain ⟨_, _, guard⟩ := Option.bind_eq_some_iff.mp pruned
      obtain ⟨enabled, _, result⟩ := Option.bind_eq_some_iff.mp guard
      by_cases removable : enabled.truthy = true
      · rw [if_pos removable] at result
        cases result
        have other : name ≠ actor := by
          intro equal
          subst actor
          have absent : Cordis.PaperInverseExecution.findRow (rows.filter (fun pair => pair.1 != name)) name = none := by
            unfold Cordis.PaperInverseExecution.findRow
            rw [Option.map_eq_none_iff, List.find?_eq_none]
            intro pair member
            have distinct := (List.mem_filter.mp member).2
            simp_all
          simp [absent] at newRow
        have same : Cordis.PaperInverseExecution.findRow
            (rows.filter (fun pair => pair.1 != actor)) name = Cordis.PaperInverseExecution.findRow rows name := by
          unfold Cordis.PaperInverseExecution.findRow
          rw [List.find?_filter]
          have predicate : (fun pair : A × Cordis.RealmSource.Row α =>
              decide ((pair.1 != actor) = true ∧ (pair.1 == name) = true)) = fun pair => pair.1 == name := by
            funext pair
            by_cases selected : pair.1 = name <;> simp [selected, other]
          rw [predicate]
        change Cordis.PaperInverseExecution.findRow rows name = some old at oldRow
        change Cordis.PaperInverseExecution.findRow (rows.filter (fun pair => pair.1 != actor)) name = some new at newRow
        rw [oldRow, newRow] at same
        exact congrArg Cordis.PaperInverseExecution.readStack (Option.some.inj same)
      · rw [if_neg removable] at result
        cases result
        exact congrArg Cordis.PaperInverseExecution.readStack (Option.some.inj (newRow.symm.trans oldRow))
    | @commit rows world work result committed =>
      cases result with
      | none => cases projects
      | some result =>
        cases label : Cordis.PaperLiveTrace.label result.rule with
        | none => simp [Cordis.PaperLiveTrace.Projects, label] at projects
        | some rule =>
          have selected : target = ⟨rule, work.actor⟩ := by
            simpa [Cordis.PaperLiveTrace.Projects, label] using projects
          subst target
          have allowed : rule ≠ .insert ∧ rule ≠ .retire ∧ rule ≠ .remove := by
            unfold Cordis.PaperLiveTrace.label at label
            split at label <;> cases label <;> decide
          rcases command with same | same | same
          · exact False.elim (allowed.1 same)
          · exact False.elim (allowed.2.1 same)
          · exact False.elim (allowed.2.2 same)

/-- In a successful accepted unload, cleanup preserves the literal
accumulators of other actors. The unloading actor's raw stack is empty
when the guarded output selects an empty logical stack. -/
theorem accepted_unload_stack_update {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    (callbacks : Callbacks α) (step : RecordedStep α World)
    (ran : Cordis.PaperLiveHistory.Event host fresh step.before step.source step.after)
    (projects : Cordis.PaperLiveTrace.Projects step.before.rows step.after.rows step.source (some step.target))
    (unload : step.target.rule = .unload) (ordinary : Ordinary step.source)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh step.before)
    (races : Cordis.PaperHostTrace.PendingRetirements step.before)
    (prior : Represents callbacks step.before.rows) (later : Represents callbacks step.after.rows)
    (logical : ∀ name, PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks step.after.rows)) name =
      if name = step.target.actor then []
      else PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks step.before.rows)) name) :
    ∀ name, rawSaved step.after.rows name =
      if name = step.target.actor then [] else rawSaved step.before.rows name := by
  have lifecycle : ¬ (step.target.rule = .insert ∨ step.target.rule = .retire ∨ step.target.rule = .remove) := by
    simp [unload]
  obtain ⟨work, result, pending, source, acting, label, committed, output⟩ :=
    accepted_lifecycle_commit step ran projects lifecycle
  rw [source] at ordinary
  have action := (ordinary_commit_labels _ _ _ _ ordinary committed).2.2.2.mp (unload ▸ label)
  intro name
  by_cases same : name = step.target.actor
  · rw [if_pos same]
    exact List.map_eq_nil_iff.mp
      ((raw_saved_projects callbacks step.after.rows later name).trans (by simpa only [if_pos same] using logical name))
  · rw [if_neg same]
    apply raw_saved_stable_of_field callbacks _ _ name prior later (by simpa only [if_neg same] using logical name)
    rw [output]
    exact committed_unload_foreign_field work pending saved races action ordinary callbacks prior
      result committed name (.keyword ":accumulator") (by simpa only [acting] using same)
      (fun eq => (by decide : ":accumulator" ≠ ":table") (Cordis.CoreRegistrySource.Atom.keyword.inj eq))
      (fun eq => (by decide : ":accumulator" ≠ ":retired") (Cordis.CoreRegistrySource.Atom.keyword.inj eq))

/-- Across every ordinary accepted rule, logical stack stability entails
literal stack stability on represented cuts. Preparation representation
is used for forward and identity commits. -/
theorem accepted_stack_stable {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    (callbacks : Callbacks α) (step : RecordedStep α World)
    (ran : Cordis.PaperLiveHistory.Event host fresh step.before step.source step.after)
    (projects : Cordis.PaperLiveTrace.Projects step.before.rows step.after.rows step.source (some step.target))
    (ordinary : Ordinary step.source)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh step.before)
    (races : Cordis.PaperHostTrace.PendingRetirements step.before)
    (prior : Represents callbacks step.before.rows) (later : Represents callbacks step.after.rows)
    (prepared : ∀ work, step.before.pending = some work → work.prepared.action ≠ .unload →
      Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source)
    (name : A)
    (logical : PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks step.after.rows)) name =
      PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks step.before.rows)) name) :
    rawSaved step.after.rows name = rawSaved step.before.rows name := by
  by_cases command : step.target.rule = .insert ∨ step.target.rule = .retire ∨ step.target.rule = .remove
  · exact accepted_command_stack_stable callbacks step ran projects command prior later name logical
  obtain ⟨work, result, pending, source, _, _, committed, output⟩ :=
    accepted_lifecycle_commit step ran projects command
  rw [source] at ordinary
  rw [output] at later logical ⊢
  by_cases unload : work.prepared.action = .unload
  · by_cases acting : name = work.actor
    · subst name
      obtain ⟨_, _, _, updated, _, frame, fields⟩ :=
        Cordis.PaperLiveUnloadControl.commit_fields step.before.rows work.actor work.prepared result
          unload ordinary committed
      have empty : rawSaved result.state work.actor = [] := by
        unfold rawSaved
        rw [frame, if_pos rfl, Option.bind_some]
        have word : Cordis.PaperInverseExecution.readStack updated = some [] := by
          unfold Cordis.PaperInverseExecution.readStack
          rw [show Cordis.CoreRegistrySource.lookup updated (.keyword ":accumulator") = none from fields ":accumulator"]
          rfl
        cases parsed : Cordis.PaperStepExecution.decodeEntry updated with
        | none => rfl
        | some entry => simp [word]
      have projected := (raw_saved_projects callbacks result.state later work.actor).trans
        (logical.trans (raw_saved_projects callbacks step.before.rows prior work.actor).symm)
      rw [empty, List.map_nil] at projected
      exact empty.trans (List.map_eq_nil_iff.mp projected.symm).symm
    · apply raw_saved_stable_of_field callbacks _ _ name prior later logical
      exact committed_unload_foreign_field work pending saved races unload ordinary callbacks prior
        result committed name (.keyword ":accumulator") acting
        (fun eq => (by decide : ":accumulator" ≠ ":table") (Cordis.CoreRegistrySource.Atom.keyword.inj eq))
        (fun eq => (by decide : ":accumulator" ≠ ":retired") (Cordis.CoreRegistrySource.Atom.keyword.inj eq))
  · obtain ⟨sourceRep, named⟩ := prepared work pending unload
    by_cases land : work.prepared.action = .land
    · exact committed_forward_stack_stable callbacks work pending saved races land ordinary sourceRep
        named prior result committed later name logical
    · have identity : work.prepared.action = .begin ∨ work.prepared.action = .leave ∨
          work.prepared.action = .divert ∨
          work.prepared.action = .land ∧ work.prepared.undo = none := by
        cases action : work.prepared.action <;> simp_all
      exact committed_identity_stack_stable callbacks work pending saved races ordinary sourceRep
        named prior result committed later identity name logical

/-- At a represented cut, positions of the raw word pair with the
non-Unit occurrences of the stamped word. In particular a cleared stamped
word forces an empty raw stack without a separate raw clear premise. -/
theorem raw_saved_pairs (callbacks : Callbacks α) (rows : Cordis.RealmSource.Rows α)
    (represented : Represents callbacks rows) (actor : A)
    (full : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (visible : Cordis.PaperAccumulator.normalize full = decode callbacks rows)
    (notes : Vestigial.CutNotes A A D)
    (recorded : GuardedSuffix.SavedWordsAgree (registry full) notes) :
    ∃ paired : List (Token α × BirthCapture), paired.map Prod.fst = rawSaved rows actor ∧
      paired.map Prod.snd = withoutUnits (notes.2 actor) ∧
      ∀ pair ∈ paired, inverse (Cordis.PaperLiveRegistry.inverse callbacks pair.1) = pair.2.token := by
  have aligned := normalized_saved_words_agree full notes recorded actor
  rw [visible] at aligned
  exact pair_projected_stack callbacks _ _ ((raw_saved_projects callbacks rows represented actor).trans aligned.symm)

/-- The actual guarded step determines the filtered logical stack update.
Unit landings leave the filtered stack untouched, while every other
capture is prepended with the index of that landing. -/
theorem filtered_stack_update {paper : LivePaperProgram} {last : Nat}
    (trace : GuardedHistory.Trace paper last) {t : Nat} (bounded : t < last) (actor : A) :
    let before := withoutUnits ((trace.notes t).2 actor)
    let after := withoutUnits ((trace.notes (t + 1)).2 actor)
    after = [] ∨ after = before ∨
      ∃ token : PaperCordis.Stages.Inverse A A D,
        token ≠ .unit ∧ actor = trace.actor t ∧ after = ⟨token, t + 1⟩ :: before ∧
        ∀ name, PaperCordis.PartialReplayRegistry.saved (trace.state (t + 1)) name =
          if name = trace.actor t then token :: PaperCordis.PartialReplayRegistry.saved (trace.state t) name
          else PaperCordis.PartialReplayRegistry.saved (trace.state t) name := by
  have projected := trace.projects t (Nat.le_of_lt bounded)
  rw [trace.notes_eq (t + 1) bounded, trace.notes_eq t (Nat.le_of_lt bounded)]
  simp only [Vestigial.cutNotes, IncarnationReplay.track]
  have beforeProjection : ∀ name, (IncarnationReplay.track trace.state trace.actor t name).map
      IncarnationReplay.Capture.token = PaperCordis.PartialReplayRegistry.saved (trace.state t) name := by
    rw [trace.notes_eq t (Nat.le_of_lt bounded)] at projected
    exact projected
  cases trace.replayEvent bounded with
  | control _ stable =>
    rw [IncarnationReplay.advance_control _ _ _ beforeProjection stable]
    exact Or.inr (Or.inl rfl)
  | cleanup _ _ _ cleared _ =>
    rw [IncarnationReplay.advance_cleanup _ _ _ cleared]
    by_cases same : actor = trace.actor t
    · exact Or.inl (by simp [same, withoutUnits])
    · exact Or.inr (Or.inl (by simp [same]))
  | @capture _ _ code token next landed tables pushed presence =>
    rw [IncarnationReplay.advance_capture _ _ _ _ pushed]
    by_cases same : actor = trace.actor t
    · by_cases unit : token = .unit
      · subst token
        exact Or.inr (Or.inl (by simp [same, withoutUnits]))
      · refine Or.inr (Or.inr ⟨token, unit, same, ?_, pushed⟩)
        cases token <;> simp_all [withoutUnits]
    · exact Or.inr (Or.inl (by simp [same]))

/-- A guarded step whose saved word grows has a forward rule label.
Control and cleanup steps preserve the length or clear the word. -/
theorem guarded_growth_is_forward {paper : LivePaperProgram} {last : Nat}
    (trace : GuardedHistory.Trace paper last) {t : Nat} (bounded : t < last)
    (grows : (PaperCordis.PartialReplayRegistry.saved (trace.state t) (trace.actor t)).length <
      (PaperCordis.PartialReplayRegistry.saved (trace.state (t + 1)) (trace.actor t)).length) :
    trace.rule t = .iter ∨ trace.rule t = .finish ∨ trace.rule t = .divert := by
  have noControl (stable : PaperCordis.PartialReplayRegistry.saved (trace.state (t + 1)) (trace.actor t) =
      PaperCordis.PartialReplayRegistry.saved (trace.state t) (trace.actor t)) : False := by
    rw [stable] at grows
    exact (Nat.lt_irrefl _) grows
  have noCleanup (empty : PaperCordis.PartialReplayRegistry.saved (trace.state (t + 1)) (trace.actor t) = []) :
      False := by
    rw [empty] at grows
    exact (Nat.not_lt_zero _) grows
  rcases GuardedHistory.transition_cases (trace.step t bounded).1 with native | ⟨actor, selected, cleanup⟩
  · change PaperCordis.Labeled.Step paper (trace.rule t) (trace.actor t) (trace.state t) (trace.state (t + 1)) at native
    generalize trace.rule t = rule at native ⊢
    generalize actorEq : trace.actor t = acting at native noControl noCleanup
    generalize beforeEq : trace.state t = before at native noControl
    generalize afterEq : trace.state (t + 1) = after at native noControl noCleanup
    cases native with
    | iter => exact Or.inl rfl
    | finish => exact Or.inr (Or.inl rfl)
    | divert => exact Or.inr (Or.inr rfl)
    | insert _ _ component parent ready =>
      apply False.elim (noControl _)
      simp [PaperCordis.PartialReplayRegistry.saved, PaperCordis.Calculus.put, ready.1,
        PaperCordis.Calculus.fresh, PaperCordis.Calculus.Phase.accumulator]
    | retire =>
      apply False.elim (noControl _)
      unfold PaperCordis.PartialReplayRegistry.saved PaperCordis.Calculus.retire PaperCordis.Calculus.modify
      split <;> cases before acting <;> rfl
    | remove _ _ removable =>
      apply False.elim (noControl _)
      unfold PaperCordis.Calculus.Removable at removable
      cases found : before acting with
      | none => simp [found] at removable
      | some fiber =>
        simp only [found] at removable
        simp [PaperCordis.PartialReplayRegistry.saved, PaperCordis.Calculus.erase, found, removable.2.1,
          PaperCordis.Calculus.Phase.accumulator]
    | begin _ _ fiber view present inactive _ _ =>
      apply False.elim (noControl _)
      rw [PaperCordis.PartialReplayRegistry.saved_mark _ _ _ present]
      simp [PaperCordis.PartialReplayRegistry.saved, present, inactive, PaperCordis.Calculus.Phase.accumulator]
    | leave _ _ fiber word view present phase _ =>
      apply False.elim (noControl _)
      rw [PaperCordis.PartialReplayRegistry.saved_mark _ _ _ present]
      simp [PaperCordis.PartialReplayRegistry.saved, present, phase, PaperCordis.Calculus.Phase.accumulator]
    | unload _ _ fiber word view present phase free =>
      apply False.elim (noCleanup _)
      obtain ⟨after, landed, _⟩ := PaperCordis.Ordering.discharge_existing_phases before word acting fiber present
      rw [PaperCordis.PartialReplayRegistry.saved_mark _ _ _ landed, if_pos rfl]
      rfl
  · apply False.elim
    have selectedActor : trace.actor t = actor := by
      unfold GuardedHistory.Trace.actor
      rw [selected]
      rfl
    obtain ⟨row, view, present, phase, free, output⟩ := cleanup
    obtain ⟨after, landed, _, _, _⟩ := IncarnationReplay.replay_keeps_control
      (trace.notes t).1 ((trace.notes t).2 actor) (trace.state t) actor row present
    apply noCleanup
    rw [selectedActor, output, PaperCordis.PartialReplayRegistry.saved_mark _ _ _ landed, if_pos rfl]
    rfl

/-- For a growing filtered word, obtain the exact raw push and its capture
event directly from the accepted history. The normalization equalities
supply the two stack alignments. -/
theorem AcceptedRecords.capture_of_filtered_push {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D} {world : World}
    {after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh (.idle [] world) events steps after)
    (ordinary : ∀ event ∈ events, Ordinary event)
    {paper : LivePaperProgram} {last : Nat} (trace : GuardedHistory.Trace paper last)
    (full : Nat → Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (t : Nat) (bounded : t < steps.length) (within : t < last)
    (beforeCut : trace.state t = registry (full t))
    (afterCut : trace.state (t + 1) = registry (full (t + 1)))
    (beforeRows : Cordis.PaperAccumulator.normalize (full t) = decode callbacks steps[t].before.rows)
    (afterRows : Cordis.PaperAccumulator.normalize (full (t + 1)) = decode callbacks steps[t].after.rows)
    (prior : Represents callbacks steps[t].before.rows) (later : Represents callbacks steps[t].after.rows)
    (lifecycle : ¬ (steps[t].target.rule = .insert ∨ steps[t].target.rule = .retire ∨
      steps[t].target.rule = .remove))
    (prepared : ∀ work, steps[t].before.pending = some work →
      work.prepared.action = .land ∧ Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source)
    (head : BirthCapture)
    (growth : withoutUnits ((trace.notes (t + 1)).2 steps[t].target.actor) =
      head :: withoutUnits ((trace.notes t).2 steps[t].target.actor)) :
    ∃ token : Token α, Cordis.PaperLiveTrace.CapturesToken steps[t].source steps[t].target.actor token ∧
      rawSaved steps[t].after.rows steps[t].target.actor =
        token :: rawSaved steps[t].before.rows steps[t].target.actor ∧
      inverse (Cordis.PaperLiveRegistry.inverse callbacks token) = head.token := by
  have beforeRecorded := trace.projects t (Nat.le_of_lt within)
  have afterRecorded := trace.projects (t + 1) (Nat.succ_le_of_lt within)
  rw [beforeCut] at beforeRecorded
  rw [afterCut] at afterRecorded
  have beforeAlign := normalized_saved_words_agree (full t) (trace.notes t) beforeRecorded steps[t].target.actor
  have afterAlign := normalized_saved_words_agree (full (t + 1)) (trace.notes (t + 1))
    afterRecorded steps[t].target.actor
  change (withoutUnits ((trace.notes (t + 1)).2 steps[t].target.actor)).map
    IncarnationReplay.Capture.token = _ at afterAlign
  rw [beforeRows] at beforeAlign
  rw [afterRows, growth] at afterAlign
  obtain ⟨seen, ran, projects, saved, races⟩ := history.source_event
    (by simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle])
    (by simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle]) steps[t] (List.getElem_mem bounded)
  exact accepted_landing_capture callbacks steps[t] ran projects lifecycle (ordinary _ seen)
    saved races prior later prepared head _ beforeAlign afterAlign

/-- The accepted forward label and a growing decoded word determine a
landing preparation. An abort can share the Divert label, but preserves
the literal stack it reads from its reloading actor. -/
theorem accepted_growth_lands {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    (callbacks : Callbacks α) (step : RecordedStep α World)
    (ran : Cordis.PaperLiveHistory.Event host fresh step.before step.source step.after)
    (projects : Cordis.PaperLiveTrace.Projects step.before.rows step.after.rows step.source (some step.target))
    (forward : step.target.rule = .iter ∨ step.target.rule = .finish ∨ step.target.rule = .divert)
    (ordinary : Ordinary step.source)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh step.before)
    (races : Cordis.PaperHostTrace.PendingRetirements step.before)
    (prior : Represents callbacks step.before.rows) (later : Represents callbacks step.after.rows)
    (preparedSources : ∀ work, step.before.pending = some work → work.prepared.action ≠ .unload →
      Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source)
    (grows : (PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks step.before.rows))
        step.target.actor).length <
      (PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks step.after.rows))
        step.target.actor).length) :
    ∀ work, step.before.pending = some work → work.prepared.action = .land := by
  have lifecycle : ¬ (step.target.rule = .insert ∨ step.target.rule = .retire ∨ step.target.rule = .remove) := by
    rcases forward with rule | rule | rule <;> simp [rule]
  obtain ⟨work, result, pending, source, acting, label, committed, output⟩ :=
    accepted_lifecycle_commit step ran projects lifecycle
  intro chosen chosenPending
  have same := Option.some.inj (chosenPending.symm.trans pending)
  subst chosen
  rw [source] at ordinary
  rw [acting, output] at grows
  rw [output] at later
  have labels := ordinary_commit_labels _ _ _ _ ordinary committed
  have excludes (rule : Cordis.Labeled.Rule)
      (different : rule ≠ .iter ∧ rule ≠ .finish ∧ rule ≠ .divert)
      (selected : Cordis.PaperLiveTrace.label result.rule = some rule) : False := by
    have labelEq := Option.some.inj (selected.symm.trans label)
    rw [← labelEq] at forward
    rcases forward with same | same | same
    · exact different.1 same
    · exact different.2.1 same
    · exact different.2.2 same
  cases action : work.prepared.action with
  | begin => exact False.elim (excludes .begin (by decide) (labels.2.1.mpr action))
  | leave => exact False.elim (excludes .leave (by decide) (labels.2.2.1.mpr action))
  | unload => exact False.elim (excludes .unload (by decide) (labels.2.2.2.mpr action))
  | land => rfl
  | divert =>
    exfalso
    obtain ⟨sourceRep, named⟩ := preparedSources work pending (by rw [action]; decide)
    obtain ⟨raw, found, phase, _⟩ := Cordis.PaperLiveLeave.saved_exit_input host fresh step.before
      work .abort pending saved action sourceRep named.1 named.2
    obtain ⟨_, race⟩ := races work pending
    obtain ⟨live, liveFound, fields⟩ := Cordis.PaperLiveLeave.retirements_actor race work.actor raw found
    have loading : Cordis.PaperLiveRegistry.read live ":phase" = .scalar (.keyword ":reloading") := by
      unfold Cordis.PaperLiveRegistry.read at phase ⊢
      rw [fields ":phase" (by decide), phase]
      rfl
    obtain ⟨entry, stack, _, parsed, reload, stored, _, _⟩ :=
      Cordis.PaperLiveLanding.reloading_actor callbacks step.before.rows work.actor live prior liveFound loading
    have initial : rawSaved step.before.rows work.actor = stack := by
      simp [rawSaved, liveFound, parsed, reload, stored]
    have exactExit := exit_prepared_exact work pending saved .abort action sourceRep named
    rw [exactExit] at committed
    have read := (Cordis.PaperLiveLeave.commit_stack step.before.rows work.actor live .abort liveFound committed).trans stored
    have nonempty : PaperCordis.PartialReplayRegistry.saved
        (registry (decode callbacks result.state)) work.actor ≠ [] := by
      intro empty
      rw [empty] at grows
      exact Nat.not_lt_zero _ grows
    have final := raw_saved_of_nonempty_read callbacks _ _ later _ read nonempty
    rw [← raw_saved_projects callbacks step.before.rows prior, ← raw_saved_projects callbacks result.state later,
      initial, final] at grows
    exact Nat.lt_irrefl _ grows

/-- Read the raw identity field at an accepted cut, including a cut
designated by a birth stamp. This lookup alone does not test for birth:
a retained row exposes the same identity at successive cuts. -/
def recordedIdentityAt (steps : List (RecordedStep α World)) (child : A) : Nat → Option D
  | 0 => none
  | t + 1 => steps[t]?.bind fun step =>
      Cordis.PaperInverseExecution.rowField step.after.rows child (.keyword ":identity")

/-- An identity is indexed only at a cut whose preceding record had no
row at that name. This excludes all cuts retaining the same incarnation. -/
def recordedBirthIdentityAt (steps : List (RecordedStep α World)) (child : A) : Nat → Option D
  | 0 => none
  | t + 1 => steps[t]?.bind fun step =>
      if (Cordis.PaperInverseExecution.findRow step.before.rows child).isNone then
        recordedIdentityAt steps child (t + 1)
      else none

/-- A birth lookup within a prefix reads the same record from the whole
history. The stamp denotes the cut after the allocation. -/
theorem recordedBirthIdentityAt_take (steps : List (RecordedStep α World)) (child : A)
    {limit stamp : Nat} (within : stamp ≤ limit) :
    recordedBirthIdentityAt (steps.take limit) child stamp = recordedBirthIdentityAt steps child stamp := by
  cases stamp with
  | zero => rfl
  | succ t =>
    have earlier : t < limit := Nat.lt_of_succ_le within
    simp [recordedBirthIdentityAt, recordedIdentityAt, earlier]

/-- The live raw identity is the recorded identity at the guarded birth
stamp. A missing stamp corresponds to an absent row. A root's birth
record can have no identity field even while the row is present. -/
theorem AcceptedRecords.live_birth_identity {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D} {world : World}
    {after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh (.idle [] world) events steps after)
    (ordinary : ∀ event ∈ events, Ordinary event)
    (inputs : ∀ middle following seen event rest, events = seen ++ event :: rest →
      Cordis.PaperLiveHistory.History host fresh (.idle [] world) seen middle →
      Cordis.PaperLiveHistory.Event host fresh middle event following →
      Represents callbacks middle.rows ∧ ∀ work, middle.pending = some work →
        Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source)
    {paper : LivePaperProgram} {last : Nat} (length : steps.length = last)
    (trace : GuardedHistory.Trace paper last)
    (full : Nat → Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (states : ∀ t, t ≤ last → trace.state t = registry (full t))
    (endpoint : Cordis.PaperAccumulator.normalize (full last) = decode callbacks after.rows)
    (lastRep : Represents callbacks after.rows)
    (cuts : ∀ t (_ : t < steps.length),
      Cordis.PaperAccumulator.normalize (full t) = decode callbacks steps[t].before.rows ∧
      Cordis.PaperAccumulator.normalize (full (t + 1)) = decode callbacks steps[t].after.rows ∧
      Represents callbacks steps[t].before.rows)
    (child : A) :
    Cordis.PaperInverseExecution.rowField after.rows child (.keyword ":identity") =
      ((trace.notes last).1 child).bind (recordedBirthIdentityAt steps child) := by
  subst last
  have rawAbsent {i : Nat} (bounded : i ≤ steps.length) (rows : Cordis.RealmSource.Rows α)
      (visible : Cordis.PaperAccumulator.normalize (full i) = decode callbacks rows)
      (represented : Represents callbacks rows) (absent : trace.state i child = none) :
      Cordis.PaperInverseExecution.findRow rows child = none := by
    have sourceAbsent := (registry_absent (full i) child).mp ((congrFun (states i bounded) child).symm.trans absent)
    have decoded : decode callbacks rows child = none := by
      rw [← visible]
      simp [Cordis.PaperAccumulator.normalize, sourceAbsent]
    cases found : Cordis.PaperInverseExecution.findRow rows child with
    | none => rfl
    | some row =>
      obtain ⟨_, interpreted⟩ := represented child row found
      simp [Cordis.PaperLiveRegistry.decode, found, interpreted] at decoded
  cases current : (trace.notes steps.length).1 child with
  | none =>
    have absent := (trace.births_agree steps.length (Nat.le_refl _) child).mp current
    simp [Cordis.PaperInverseExecution.rowField, rawAbsent (Nat.le_refl _) _ endpoint lastRep absent]
  | some stamp =>
    obtain ⟨t, bounded, birth, absent, same⟩ := history.current_identity_at_stamp ordinary inputs trace full
      states endpoint (fun t bounded => (cuts t bounded).2.1) child stamp current
    have missing := rawAbsent (Nat.le_of_lt bounded) _ (cuts t bounded).1 (cuts t bounded).2.2 absent
    simp [birth, recordedBirthIdentityAt, recordedIdentityAt, List.getElem?_eq_getElem bounded, missing, same]

/-- At the preparation cut of an accepted commit, read the current
identity using birth stamps from its guarded prefix and records from the
whole source history. Ignored events before the commit remain in scope. -/
theorem AcceptedRecords.live_birth_identity_before {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D} {world : World}
    {after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh (.idle [] world) events steps after)
    (ordinary : ∀ event ∈ events, Ordinary event)
    (inputs : ∀ middle following seen event rest, events = seen ++ event :: rest →
      Cordis.PaperLiveHistory.History host fresh (.idle [] world) seen middle →
      Cordis.PaperLiveHistory.Event host fresh middle event following →
      Represents callbacks middle.rows ∧ ∀ work, middle.pending = some work →
        Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source)
    {paper : LivePaperProgram} {t : Nat} (bounded : t < steps.length)
    (trace : GuardedHistory.Trace paper t)
    (full : Nat → Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (states : ∀ i, i ≤ t → trace.state i = registry (full i))
    (endpoint : Cordis.PaperAccumulator.normalize (full t) = decode callbacks steps[t].before.rows)
    (lastRep : Represents callbacks steps[t].before.rows)
    (cuts : ∀ i (_ : i < t) (inside : i < steps.length),
      Cordis.PaperAccumulator.normalize (full i) = decode callbacks steps[i].before.rows ∧
      Cordis.PaperAccumulator.normalize (full (i + 1)) = decode callbacks steps[i].after.rows ∧
      Represents callbacks steps[i].before.rows)
    (child : A) :
    Cordis.PaperInverseExecution.rowField steps[t].before.rows child (.keyword ":identity") =
      ((trace.notes t).1 child).bind (recordedBirthIdentityAt steps child) := by
  obtain ⟨earlier, remaining, joined, prefixRun⟩ := history.before_record t bounded
  have length : (steps.take t).length = t := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt bounded)]
  have raw := prefixRun.live_birth_identity
    (fun event member => ordinary event (joined ▸ List.mem_append_left _ member))
    (by
      intro middle following seen event rest split ran acted
      exact inputs middle following seen event (rest ++ steps[t].source :: remaining)
        (by rw [joined, split]; simp only [List.append_assoc, List.cons_append]) ran acted)
    length trace full states endpoint lastRep
    (by
      intro i inside
      have before : i < t := by omega
      simpa only [List.getElem_take] using cuts i before (Nat.lt_trans before bounded))
    child
  rw [raw]
  cases current : (trace.notes t).1 child with
  | none => rfl
  | some stamp =>
    have birth : Incarnation.birthAt trace.state child t = some stamp := by
      rw [trace.notes_eq t (Nat.le_refl _)] at current
      exact current
    exact recordedBirthIdentityAt_take steps child (Incarnation.resident_of_birthAt birth).ordered

/-- An accepted retirement capture identifies the allocation that supplied
its token. A host with truthy allocations therefore has truthy retirement
tokens at their recorded birth stamps. -/
theorem AcceptedRecords.retirement_token_truthy
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D} {world : World}
    {after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh (.idle [] world) events steps after)
    (ordinary : ∀ event ∈ events, Ordinary event)
    (allocates : ∀ world, (host.forward.allocate world).1.truthy = true)
    (t : Nat) (bounded : t < steps.length) (child : A) (token : D)
    (captured : Cordis.PaperLiveTrace.CapturesToken steps[t].source steps[t].target.actor (.retire child token)) :
    token.truthy = true := by
  obtain ⟨_, _, _, _, _, _, _, _, birth, _, _⟩ := history.retirement_allocation
    (by simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle])
    (by simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle])
    ordinary steps[t] (List.getElem_mem bounded) child token captured
  obtain ⟨_, inherited, _, _, allocated⟩ := birth
  simpa only [allocated] using allocates inherited

/-- Every paired token at a represented cut comes from its stamped accepted
commit. Stable steps preserve the literal stack by the accepted runtime
rules. Growing steps identify their landing preparation from the commit. -/
theorem AcceptedRecords.capture_history {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D} {world : World}
    {after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh (.idle [] world) events steps after)
    (ordinary : ∀ event ∈ events, Ordinary event)
    {paper : LivePaperProgram} {last : Nat} (trace : GuardedHistory.Trace paper last)
    (prefixBound : last ≤ steps.length)
    (full : Nat → Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (rows : Nat → Cordis.RealmSource.Rows α) (initial : rows 0 = [])
    (cuts : ∀ t, t ≤ last → trace.state t = registry (full t) ∧
      Cordis.PaperAccumulator.normalize (full t) = decode callbacks (rows t) ∧ Represents callbacks (rows t))
    (indexed : ∀ t (_ : t < last) (_ : t < steps.length), rows t = steps[t].before.rows ∧
      rows (t + 1) = steps[t].after.rows ∧ trace.actor t = steps[t].target.actor ∧
      trace.rule t = ruleLabel steps[t].target.rule)
    (preparedSources : ∀ t (_ : t < last) (_ : t < steps.length) work, steps[t].before.pending = some work →
      work.prepared.action ≠ .unload →
        Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source)
    (time : Nat) (bounded : time ≤ last) (actor : A)
    (paired : List (Token α × BirthCapture))
    (raw : paired.map Prod.fst = rawSaved (rows time) actor)
    (stamped : paired.map Prod.snd = withoutUnits ((trace.notes time).2 actor))
    (matchesToken : ∀ pair ∈ paired,
      inverse (Cordis.PaperLiveRegistry.inverse callbacks pair.1) = pair.2.token) :
    ∀ pair ∈ paired, ∃ (t : Nat) (inside : t < steps.length),
      t < time ∧ pair.2.index = t + 1 ∧ steps[t].target.actor = actor ∧
      Cordis.PaperLiveTrace.CapturesToken steps[t].source actor pair.1 ∧
      ∀ child token, pair.1 = .retire child token →
        recordedBirthIdentityAt steps child pair.2.index = some token := by
  suffices provenance : ∀ pair ∈ paired, ∃ (t : Nat) (inside : t < steps.length),
      t < time ∧ pair.2.index = t + 1 ∧ steps[t].target.actor = actor ∧
      Cordis.PaperLiveTrace.CapturesToken steps[t].source actor pair.1 by
    intro pair member
    obtain ⟨t, inside, earlier, stamp, acting, captured⟩ := provenance pair member
    refine ⟨t, inside, earlier, stamp, acting, captured, ?_⟩
    intro child token retired
    have projected := matchesToken pair member
    rw [retired] at projected
    have retirement : pair.2.token = .retire child := projected.symm
    have stampedMember : pair.2 ∈ (trace.notes time).2 actor := by
      have filtered : pair.2 ∈ withoutUnits ((trace.notes time).2 actor) :=
        stamped ▸ List.mem_map_of_mem member
      exact (List.mem_filter.mp filtered).1
    obtain ⟨_, birth, birthBound, birthStamp, _, _, _, _, landed, _, _⟩ :=
      trace.capture_origin time bounded actor pair.2 stampedMember
    have sameBirth : birth = t := by omega
    subst birth
    have absent : trace.state t child = none := by
      rw [retirement] at landed
      cases landed with
      | instantiate _ _ _ component _ _ ready => exact ready.1
    have within : t < last := by omega
    obtain ⟨beforeRows, _, _, _⟩ := indexed t within inside
    obtain ⟨beforeCut, beforeDecode, prior⟩ := cuts t (Nat.le_of_lt within)
    have sourceAbsent := (registry_absent (full t) child).mp ((congrFun beforeCut child).symm.trans absent)
    have decoded : decode callbacks steps[t].before.rows child = none := by
      rw [← beforeRows, ← beforeDecode]
      simp [Cordis.PaperAccumulator.normalize, sourceAbsent]
    have rawAbsent : Cordis.PaperInverseExecution.findRow steps[t].before.rows child = none := by
      cases found : Cordis.PaperInverseExecution.findRow steps[t].before.rows child with
      | none => rfl
      | some row =>
        have represented : Represents callbacks steps[t].before.rows := beforeRows ▸ prior
        obtain ⟨_, interpreted⟩ := represented child row found
        simp [Cordis.PaperLiveRegistry.decode, found, interpreted] at decoded
    rw [stamp, recordedBirthIdentityAt, List.getElem?_eq_getElem inside, Option.bind_some, if_pos (by simp [rawAbsent]),
      recordedIdentityAt, List.getElem?_eq_getElem inside, Option.bind_some]
    exact history.retirement_identity_at_commit
      (by simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle])
      (by simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle])
      ordinary steps[t] (List.getElem_mem inside) child token
      (by simpa only [acting, ← retired] using captured)
  apply paired_capture_provenance trace prefixBound (fun t => rawSaved (rows t)) _ _ time bounded actor paired raw stamped
  · intro name
    simp [initial, rawSaved, Cordis.PaperInverseExecution.findRow]
  · intro t within name
    have inside : t < steps.length := Nat.lt_of_lt_of_le within prefixBound
    obtain ⟨beforeRows, afterRows, acting, rule⟩ := indexed t within inside
    obtain ⟨beforeCut, beforeDecode, prior⟩ := cuts t (Nat.le_of_lt within)
    obtain ⟨afterCut, afterDecode, later⟩ := cuts (t + 1) (Nat.succ_le_of_lt within)
    rcases filtered_stack_update trace within name with empty | same | ⟨token, _, actorEq, growth, pushedWord⟩
    · have recorded := trace.projects (t + 1) (Nat.succ_le_of_lt within)
      rw [afterCut] at recorded
      obtain ⟨word, rawWord, stampedWord, _⟩ :=
        raw_saved_pairs callbacks (rows (t + 1)) later name (full (t + 1)) afterDecode _ recorded
      have wordEmpty := List.map_eq_nil_iff.mp (stampedWord.trans empty)
      exact Or.inl ⟨by simpa only [wordEmpty, List.map_nil] using rawWord.symm, empty⟩
    · have beforeRecorded := trace.projects t (Nat.le_of_lt within)
      have afterRecorded := trace.projects (t + 1) (Nat.succ_le_of_lt within)
      rw [beforeCut] at beforeRecorded
      rw [afterCut] at afterRecorded
      have beforeAlign := normalized_saved_words_agree (full t) (trace.notes t) beforeRecorded name
      have afterAlign := normalized_saved_words_agree (full (t + 1)) (trace.notes (t + 1)) afterRecorded name
      rw [beforeDecode, beforeRows] at beforeAlign
      rw [afterDecode, afterRows] at afterAlign
      have logical := afterAlign.symm.trans
        ((congrArg (List.map IncarnationReplay.Capture.token) same).trans beforeAlign)
      obtain ⟨seen, ran, projects, saved, races⟩ := history.source_event
        (by simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle])
        (by simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle]) steps[t] (List.getElem_mem inside)
      have literal := accepted_stack_stable callbacks steps[t] ran projects (ordinary _ seen) saved races
        (beforeRows ▸ prior) (afterRows ▸ later) (preparedSources t within inside) name logical
      exact Or.inr (Or.inl ⟨by simpa only [beforeRows, afterRows] using literal, same⟩)
    · rw [acting] at actorEq
      subst name
      have grows : (PaperCordis.PartialReplayRegistry.saved (trace.state t) (trace.actor t)).length <
          (PaperCordis.PartialReplayRegistry.saved (trace.state (t + 1)) (trace.actor t)).length := by
        rw [pushedWord, if_pos rfl]
        exact Nat.lt_succ_self _
      have forward := guarded_growth_is_forward trace within grows
      rw [rule] at forward
      have forwardLabel : steps[t].target.rule = .iter ∨ steps[t].target.rule = .finish ∨
          steps[t].target.rule = .divert := by
        cases label : steps[t].target.rule <;> simp [label, ruleLabel] at forward ⊢
      have lifecycle : ¬ (steps[t].target.rule = .insert ∨ steps[t].target.rule = .retire ∨
          steps[t].target.rule = .remove) := by
        rcases forwardLabel with label | label | label <;> simp [label]
      have beforeRecorded := trace.projects t (Nat.le_of_lt within)
      have afterRecorded := trace.projects (t + 1) (Nat.succ_le_of_lt within)
      rw [beforeCut] at beforeRecorded
      rw [afterCut] at afterRecorded
      have beforeAlign := normalized_saved_words_agree (full t) (trace.notes t) beforeRecorded steps[t].target.actor
      have afterAlign := normalized_saved_words_agree (full (t + 1)) (trace.notes (t + 1))
        afterRecorded steps[t].target.actor
      change (withoutUnits ((trace.notes (t + 1)).2 steps[t].target.actor)).map
        IncarnationReplay.Capture.token = _ at afterAlign
      rw [beforeDecode, beforeRows] at beforeAlign
      rw [afterDecode, afterRows, growth] at afterAlign
      have sourceGrowth : (PaperCordis.PartialReplayRegistry.saved
          (registry (decode callbacks steps[t].before.rows)) steps[t].target.actor).length <
          (PaperCordis.PartialReplayRegistry.saved
            (registry (decode callbacks steps[t].after.rows)) steps[t].target.actor).length := by
        rw [← beforeAlign, ← afterAlign, List.map_cons]
        exact Nat.lt_succ_self _
      obtain ⟨seen, ran, projects, saved, races⟩ := history.source_event
        (by simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle])
        (by simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle]) steps[t] (List.getElem_mem inside)
      have landing := accepted_growth_lands callbacks steps[t] ran projects forwardLabel (ordinary _ seen)
        saved races (beforeRows ▸ prior) (afterRows ▸ later) (preparedSources t within inside) sourceGrowth
      have prepared work (pending : steps[t].before.pending = some work) :
          work.prepared.action = .land ∧ Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source := by
        have land := landing work pending
        exact ⟨land, preparedSources t within inside work pending (by rw [land]; decide)⟩
      obtain ⟨sourceToken, captured, pushed, _⟩ := history.capture_of_filtered_push ordinary trace full
        t inside within beforeCut afterCut (beforeDecode.trans (congrArg (decode callbacks) beforeRows))
        (afterDecode.trans (congrArg (decode callbacks) afterRows))
        (beforeRows ▸ prior) (afterRows ▸ later) lifecycle prepared ⟨token, t + 1⟩ growth
      exact Or.inr (Or.inr ⟨sourceToken, ⟨token, t + 1⟩,
        by simpa only [beforeRows, afterRows] using pushed, growth, rfl, rfl, captured⟩)

/-- Build the guarded unload operands from an accepted prefix. Allocation
truthiness and freshness, comparison, and reached inverse callbacks are
host contracts. The identity records come from the accepted commits. -/
theorem AcceptedRecords.guarded_unload_operands {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D} {world : World}
    {after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh (.idle [] world) events steps after)
    (ordinary : ∀ event ∈ events, Ordinary event)
    (inputs : ∀ middle following seen event rest, events = seen ++ event :: rest →
      Cordis.PaperLiveHistory.History host fresh (.idle [] world) seen middle →
      Cordis.PaperLiveHistory.Event host fresh middle event following →
      Represents callbacks middle.rows ∧ ∀ work, middle.pending = some work →
        Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source)
    {paper : LivePaperProgram} {t : Nat} (bounded : t < steps.length)
    (trace : GuardedHistory.Trace paper t)
    (full : Nat → Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (rows : Nat → Cordis.RealmSource.Rows α) (initial : rows 0 = [])
    (cuts : ∀ i, i ≤ t → trace.state i = registry (full i) ∧
      Cordis.PaperAccumulator.normalize (full i) = decode callbacks (rows i) ∧ Represents callbacks (rows i))
    (indexed : ∀ i (_ : i < steps.length), rows i = steps[i].before.rows ∧ rows (i + 1) = steps[i].after.rows)
    (labels : ∀ i (_ : i < t) (_ : i < steps.length),
      trace.rule i = ruleLabel steps[i].target.rule ∧ trace.actor i = steps[i].target.actor)
    (prepared : ∀ i (_ : i < t) (_ : i < steps.length) work, steps[i].before.pending = some work →
      work.prepared.action ≠ .unload → Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source)
    (work : Cordis.PaperHostTrace.Pending α World) (pending : steps[t].before.pending = some work)
    (unload : work.prepared.action = .unload) (clean : work.prepared.error = none)
    (sourceRep : Represents callbacks work.source) (named : Cordis.PaperLiveTrace.Named work.source)
    (allocates : ∀ world, (host.forward.allocate world).1.truthy = true)
    (distinct : ∀ child first second token, recordedBirthIdentityAt steps child first = some token →
      recordedBirthIdentityAt steps child second = some token → first = second)
    (compares : ∀ (token : D) (current : Option D), token.truthy = true →
      (host.inverse.identical token (current.getD (.scalar .nil)) = true ↔ current = some token))
    (denotes : ∀ stack, Cordis.PaperStepExecution.freeze work.source work.actor (.scalar .nil) fresh =
      some (.accumulate work.actor stack) →
      ReachedInverseCallbacks host.inverse callbacks steps[t].before.rows stack [] work.world) :
    GuardedUnloadOperands host fresh callbacks steps[t].before work
      ((trace.notes t).1, fun name => withoutUnits ((trace.notes t).2 name)) := by
  obtain ⟨_, _, _, saved, races⟩ := history.source_event
    (by simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle])
    (by simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle]) steps[t] (List.getElem_mem bounded)
  have lead := (indexed t bounded).1
  obtain ⟨state, normalized, liveRep⟩ := cuts t (Nat.le_refl _)
  rw [lead] at normalized liveRep
  have current := history.live_birth_identity_before ordinary inputs bounded trace full
    (fun i inside => (cuts i inside).1) normalized liveRep (by
      intro i earlier inside
      obtain ⟨first, second⟩ := indexed i inside
      obtain ⟨_, before, rep⟩ := cuts i (Nat.le_of_lt earlier)
      obtain ⟨_, after, _⟩ := cuts (i + 1) (Nat.succ_le_of_lt earlier)
      exact ⟨first ▸ before, second ▸ after, first ▸ rep⟩)
  obtain ⟨phaseSelected, _⟩ := Cordis.PaperLiveUnloadGuard.scheduled_unload_guard callbacks
    work pending saved races unload clean sourceRep named.2 named.1
  obtain ⟨raw, actual, found, captured, frozen⟩ :=
    Cordis.PaperLiveReplay.unload_commit_stack saved races work pending unload clean
  obtain ⟨_, row, view, present, phaseExact⟩ := Cordis.PaperLiveReplay.unloading_phase callbacks
    steps[t].before.rows work.actor raw actual found captured phaseSelected liveRep
  have projection : (actual.map (inverse ∘ Cordis.PaperLiveRegistry.inverse callbacks)) =
      PaperCordis.PartialReplayRegistry.saved (registry (decode callbacks steps[t].before.rows)) work.actor := by
    simp [PaperCordis.PartialReplayRegistry.saved, present, fiber, phaseExact, phase,
      PaperCordis.Calculus.Phase.accumulator, List.map_map]
  have selectedStack : rawSaved steps[t].before.rows work.actor = actual := by
    by_cases empty : actual = []
    · have same := (raw_saved_projects callbacks _ liveRep work.actor).trans projection.symm
      rw [empty, List.map_nil] at same
      exact (List.map_eq_nil_iff.mp same).trans empty.symm
    · exact raw_saved_of_nonempty_read callbacks _ _ liveRep actual (by simp [found, captured])
        (fun missing => empty (List.map_eq_nil_iff.mp (projection.trans missing)))
  intro stack frozenWord
  have same := Option.some.inj (frozen.symm.trans frozenWord)
  cases same
  refine ⟨denotes actual frozen, ?_⟩
  intro paired rawWord stampedWord
  have recorded := trace.projects t (Nat.le_refl _)
  rw [state] at recorded
  have aligned := normalized_saved_words_agree (full t) (trace.notes t) recorded work.actor
  rw [normalized] at aligned
  obtain ⟨chosen, chosenRaw, chosenStamped, tokenMatches⟩ := pair_projected_stack callbacks actual _
    (projection.trans aligned.symm)
  have identical := paired_words_unique (rawWord.trans chosenRaw.symm) (stampedWord.trans chosenStamped.symm)
  subst paired
  have provenance := history.capture_history ordinary trace (Nat.le_of_lt bounded) full rows initial cuts
    (fun i earlier inside => ⟨(indexed i inside).1, (indexed i inside).2,
      (labels i earlier inside).2, (labels i earlier inside).1⟩)
    prepared t (Nat.le_refl _) work.actor chosen
    (chosenRaw.trans ((congrArg (fun rows => rawSaved rows work.actor) lead).trans selectedStack).symm)
    chosenStamped tokenMatches
  refine ⟨recordedBirthIdentityAt steps, ?_, current, distinct, fun _ token truthy => compares token _ truthy⟩
  intro pair member child token retirement
  obtain ⟨i, inside, _, _, acting, capturedAt, origin⟩ := provenance pair member
  exact ⟨origin child token retirement, history.retirement_token_truthy ordinary allocates i inside child token
    (by simpa only [acting, ← retirement] using capturedAt)⟩

/-- At an accepted push the raw token and the stamped logical capture
are added to the same stack position. The raw token is read from the
checked commit and the stamp is the cut immediately after it. -/
theorem AcceptedRecords.paired_push {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D} {world : World}
    {after : Snapshot α World} {events : List (Cordis.PaperLiveHistory.Label α)}
    {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh (.idle [] world) events steps after)
    (ordinary : ∀ event ∈ events, Ordinary event)
    {paper : LivePaperProgram} (trace : GuardedHistory.Trace paper steps.length)
    (t : Nat) (bounded : t < steps.length) (token : Token α)
    (acting : trace.actor t = steps[t].target.actor)
    (captured : Cordis.PaperLiveTrace.CapturesToken steps[t].source steps[t].target.actor token)
    (represented : Represents callbacks steps[t].before.rows)
    (stack : List (Token α))
    (prior : (Cordis.PaperInverseExecution.findRow steps[t].before.rows steps[t].target.actor).bind
      Cordis.PaperInverseExecution.readStack = some stack)
    (pushed : ∀ name, PaperCordis.PartialReplayRegistry.saved (trace.state (t + 1)) name =
      if name = trace.actor t then inverse (Cordis.PaperLiveRegistry.inverse callbacks token) ::
        PaperCordis.PartialReplayRegistry.saved (trace.state t) name
      else PaperCordis.PartialReplayRegistry.saved (trace.state t) name) :
    (Cordis.PaperInverseExecution.findRow steps[t].after.rows steps[t].target.actor).bind
      Cordis.PaperInverseExecution.readStack = some (token :: stack) ∧
    withoutUnits ((trace.notes (t + 1)).2 steps[t].target.actor) =
      ⟨inverse (Cordis.PaperLiveRegistry.inverse callbacks token), t + 1⟩ ::
        withoutUnits ((trace.notes t).2 steps[t].target.actor) := by
  obtain ⟨seen, ran, _, saved, _⟩ := history.source_event
    (by simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle])
    (by simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle]) steps[t] (List.getElem_mem bounded)
  refine ⟨captured.stack_push ran (ordinary _ seen) saved represented prior, ?_⟩
  rw [trace.notes_eq (t + 1) bounded, trace.notes_eq t (Nat.le_of_lt bounded)]
  change withoutUnits (IncarnationReplay.advance (trace.state t) (trace.state (t + 1)) (trace.actor t)
    (t + 1) (IncarnationReplay.track trace.state trace.actor t) steps[t].target.actor) = _
  rw [IncarnationReplay.advance_capture _ _ _ _ pushed, acting]
  simp only [Vestigial.cutNotes]
  cases token <;> rfl

/-- An accepted Begin uses the prepared source view and the actual live
commit. An inactive source row provides the empty initial saved word. -/
theorem accepted_begin_step {model : Model} {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    (step : RecordedStep α World)
    (ran : Cordis.PaperLiveHistory.Event host fresh step.before step.source step.after)
    (projects : Cordis.PaperLiveTrace.Projects step.before.rows step.after.rows step.source (some step.target))
    (begins : step.target.rule = .begin)
    (ordinary : Ordinary step.source)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh step.before)
    (races : Cordis.PaperHostTrace.PendingRetirements step.before)
    (represented : Represents callbacks step.before.rows)
    (preparedSource : ∀ work, step.before.pending = some work →
      Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source ∧
        Cordis.PaperLiveInactive.Holds work.source) :
    Represents callbacks step.after.rows ∧
      Cordis.PaperTotal.Labeled.Step model .begin step.target.actor
        (decode callbacks step.before.rows) (decode callbacks step.after.rows) := by
  obtain ⟨work, result, pending, event, acting, label, committed, output⟩ :=
    accepted_lifecycle_commit step ran projects (by simp [begins])
  rw [event] at ordinary
  have action := (ordinary_commit_labels step.before.rows work.actor work.prepared result ordinary committed).2.1.mp
    (label.trans (congrArg some begins))
  obtain ⟨sourceRep, ⟨named, unique⟩, inactive⟩ := preparedSource work pending
  obtain ⟨entries, parsed⟩ := Cordis.PaperLiveTarget.registry_at callbacks work.source sourceRep unique
  have empty : ∀ row, Cordis.PaperInverseExecution.findRow work.source work.actor = some row →
      Cordis.PaperInverseExecution.readStack row = some [] := by
    obtain ⟨actual, found, phase, _, _, _, _, _⟩ := Cordis.PaperLiveBegin.prepared_begin
      host work.source work.actor Cordis.CoreRegistrySource.nil fresh work.world step.before.world (saved work pending) action
    intro row present
    rw [found] at present
    cases present
    have rawPhase : Cordis.CoreRegistrySource.lookup actual (.keyword ":phase") =
        some (.scalar (.keyword ":inactive")) := by
      unfold Cordis.PaperLiveRegistry.read at phase
      cases stored : Cordis.CoreRegistrySource.lookup actual (.keyword ":phase") with
      | none => simp [stored, Cordis.CoreRegistrySource.nil] at phase
      | some value => simpa only [stored, Option.getD_some] using congrArg some phase
    exact inactive work.actor actual found rawPhase
  obtain ⟨_, _, _, visible, taken⟩ := Cordis.PaperLiveTarget.scheduled_begin model callbacks host fresh
    _ work pending saved races action committed sourceRep parsed named unique empty
  rw [acting, output]
  exact ⟨visible represented, taken⟩

/-- An accepted Leave commits the unloadable phase and the saved word
selected from the installed view. The source-cut interpretation supplies
the invariants used to compare the prepared view with the live target. -/
theorem accepted_leave_step {model : Model} {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    (step : RecordedStep α World)
    (ran : Cordis.PaperLiveHistory.Event host fresh step.before step.source step.after)
    (projects : Cordis.PaperLiveTrace.Projects step.before.rows step.after.rows step.source (some step.target))
    (leaves : step.target.rule = .leave) (ordinary : Ordinary step.source)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh step.before)
    (races : Cordis.PaperHostTrace.PendingRetirements step.before)
    (preparedSource : ∀ work, step.before.pending = some work →
      Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source ∧
        Cordis.Safety.Owned (decode callbacks work.source) ∧
        Cordis.WellFormed.Disjoint (decode callbacks work.source) ∧ Cordis.PaperLiveTrace.Installed work) :
    Represents callbacks step.after.rows ∧
      Cordis.PaperTotal.Labeled.Step model .leave step.target.actor
        (decode callbacks step.before.rows) (decode callbacks step.after.rows) := by
  obtain ⟨work, result, pending, event, acting, label, committed, output⟩ :=
    accepted_lifecycle_commit step ran projects (by simp [leaves])
  rw [event] at ordinary
  have action := (ordinary_commit_labels step.before.rows work.actor work.prepared result ordinary committed).2.2.1.mp
    (label.trans (congrArg some leaves))
  obtain ⟨sourceRep, ⟨named, unique⟩, owned, disjoint, installed⟩ := preparedSource work pending
  obtain ⟨_, _, _, visible, taken, _⟩ :=
    Cordis.PaperLiveLeave.saved_exit model callbacks host fresh step.before work .leave pending saved races
      action sourceRep named unique owned disjoint installed committed
  rw [acting, output]
  exact ⟨visible, taken⟩

/-- A checked landing supplies successful evaluation of its actual held
stage. This uses the primitive denotation, including the selected draw,
before the commit bracket can erase a Unit capture. -/
theorem prepared_landing_succeeds {model : Model} {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    (meaning : Cordis.PaperLiveInterpretation.PreparedStages model callbacks host fresh)
    (before : Snapshot α World) (work : Cordis.PaperHostTrace.Pending α World)
    (pending : before.pending = some work)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh before)
    (races : Cordis.PaperHostTrace.PendingRetirements before)
    (lands : work.prepared.action = .land) (ordinary : work.prepared.error = none)
    (sourceRep : Represents callbacks work.source) (represented : Represents callbacks before.rows)
    (names : Cordis.PaperLiveTrace.Named work.source) (installed : Cordis.PaperLiveTrace.Installed work)
    (owned : Cordis.Safety.Owned (decode callbacks before.rows))
    (disjoint : Cordis.WellFormed.Disjoint (decode callbacks before.rows)) :
    ∀ row code stack view, decode callbacks before.rows work.actor = some row →
      row.phase = .reloading code stack view →
      (Cordis.SemanticHead.evaluate model.program work.actor (model.draw (decode callbacks before.rows))
        code (decode callbacks before.rows)).isSome := by
  obtain ⟨raw, iterated, source, ranStage, prepared, clean⟩ :=
    Cordis.PaperLiveLanding.saved_land_input host fresh before work pending saved lands ordinary
  obtain ⟨chosen, found, sourcePhase, _⟩ :=
    Cordis.PaperLiveLandGuard.saved_land_input host fresh before work pending saved lands
      sourceRep names.1 names.2
  rw [source] at found
  cases found
  obtain ⟨_, race⟩ := races work pending
  obtain ⟨live, liveFound, fields⟩ := Cordis.PaperLiveLeave.retirements_actor race work.actor raw source
  have readField (field : String) (different : field ≠ ":retired") :
      Cordis.PaperLiveRegistry.read live field = Cordis.PaperLiveRegistry.read raw field := by
    unfold Cordis.PaperLiveRegistry.read
    rw [fields field different]
  have livePhase : Cordis.PaperLiveRegistry.read live ":phase" = .scalar (.keyword ":reloading") :=
    (readField ":phase" (by decide)).trans sourcePhase
  obtain ⟨entry, stack, fiber, parsed, loading, stored, actor, phase⟩ :=
    Cordis.PaperLiveLanding.reloading_actor callbacks before.rows work.actor live represented liveFound livePhase
  obtain ⟨_, stage, chosen⟩ := Cordis.PaperLiveInterpretation.denotes model callbacks host fresh meaning
    before work raw live iterated pending saved races lands ordinary names.1 names.2 installed source liveFound
    (readField ":iterator" (by decide)) ranStage prepared clean sourceRep represented owned disjoint
  have evaluated := Cordis.SemanticHead.evaluate_complete model.program stage
    (model.draw (decode callbacks before.rows)) chosen
  intro row code inverses view present phaseAt
  rw [actor] at present
  cases Option.some.inj present
  rw [phaseAt] at phase
  have codeEq := (Cordis.Calculus.Phase.reloading.inj phase).1
  rw [codeEq, evaluated]
  rfl

/-- The success of a held primitive survives restoring the logical Unit
entries that the raw implementation omits. -/
theorem lifted_landing_succeeds (model : Model) (respects : Cordis.PaperAccumulator.Respects model)
    (before : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D) (actor : A)
    (visibleSuccess : ∀ row code stack view, Cordis.PaperAccumulator.normalize before actor = some row →
      row.phase = .reloading code stack view →
      (Cordis.SemanticHead.evaluate model.program actor (model.draw (Cordis.PaperAccumulator.normalize before))
        code (Cordis.PaperAccumulator.normalize before)).isSome) :
    ∀ row code stack view, before actor = some row → row.phase = .reloading code stack view →
      (Cordis.SemanticHead.evaluate model.program actor (model.draw before) code before).isSome := by
  intro row code stack view present loading
  rw [← Cordis.PaperAccumulator.head_defined model respects actor code before]
  apply visibleSuccess (Cordis.PaperAccumulator.fiber row) code (Cordis.PaperAccumulator.word stack) view
  · simp [Cordis.PaperAccumulator.normalize, present]
  · simp [Cordis.PaperAccumulator.fiber, Cordis.PaperAccumulator.phase, loading]

/-- The abort selected by a recorded preparation lifts without starting
a primitive and preserves the entire logical saved word. -/
theorem lift_accepted_abort {model : Model} {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    (respects : Cordis.PaperAccumulator.Respects model)
    (step : RecordedStep α World) (work : Cordis.PaperHostTrace.Pending α World)
    (result : Committed (Cordis.RealmSource.Rows α) D)
    (pending : step.before.pending = some work)
    (aborts : work.prepared.action = .divert)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh step.before)
    (races : Cordis.PaperHostTrace.PendingRetirements step.before)
    (preparedSource : Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source ∧
        Cordis.Safety.Owned (decode callbacks work.source) ∧
        Cordis.WellFormed.Disjoint (decode callbacks work.source) ∧ Cordis.PaperLiveTrace.Installed work)
    (committed : commitPrepared step.before.rows work.actor work.prepared = some (some result))
    (prior : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (visible : Cordis.PaperAccumulator.normalize prior = decode callbacks step.before.rows) :
    result.rule = .keyword ":L-Divert" ∧
      ∃ next, Cordis.Labeled.Step model.program .divert work.actor prior next ∧
        Cordis.PaperAccumulator.normalize next = decode callbacks result.state := by
  obtain ⟨sourceRep, ⟨named, unique⟩, owned, disjoint, installed⟩ := preparedSource
  obtain ⟨label, _, _, _, _, choice⟩ :=
    Cordis.PaperLiveLeave.saved_exit model callbacks host fresh step.before work .abort pending saved races
      aborts sourceRep named unique owned disjoint installed committed
  have chosen := choice rfl
  rw [← visible] at chosen
  obtain ⟨next, selected, output⟩ := Cordis.PaperDivertChoice.lift_selected respects chosen
  refine ⟨label, next, native_of_total selected.step ?_, output⟩
  cases selected with
  | abort before actor row code stack view present phaseAt stale =>
    intro reaches
    have impossible : ¬ (savedWord prior work.actor).length <
        (savedWord (Cordis.Calculus.mark prior work.actor (.unloading stack view)) work.actor).length := by
      rw [savedWord, savedWord, Cordis.Calculus.mark_self prior work.actor row _ present]
      simp [present, phaseAt, Cordis.Calculus.Phase.accumulator]
    simp [impossible] at reaches

/-- Interpret Iter, Finish, and both branches of Divert at their actual
accepted commits. The implementation stores the normalized saved word,
so the native endpoint is compared to the decoded rows after normalization. -/
theorem accepted_forward_step {model : Model} {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D}
    (meaning : Cordis.PaperLiveInterpretation.PreparedStages model callbacks host fresh)
    (step : RecordedStep α World)
    (ran : Cordis.PaperLiveHistory.Event host fresh step.before step.source step.after)
    (projects : Cordis.PaperLiveTrace.Projects step.before.rows step.after.rows step.source (some step.target))
    (forward : step.target.rule = .iter ∨ step.target.rule = .finish ∨ step.target.rule = .divert)
    (ordinary : Ordinary step.source)
    (saved : Cordis.PaperHostTrace.SavedPreparation host fresh step.before)
    (races : Cordis.PaperHostTrace.PendingRetirements step.before)
    (represented : Represents callbacks step.before.rows)
    (owned : Cordis.Safety.Owned (decode callbacks step.before.rows))
    (disjoint : Cordis.WellFormed.Disjoint (decode callbacks step.before.rows))
    (preparedSource : ∀ work, step.before.pending = some work →
      Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source ∧
        Cordis.Safety.Owned (decode callbacks work.source) ∧
        Cordis.WellFormed.Disjoint (decode callbacks work.source) ∧ Cordis.PaperLiveTrace.Installed work) :
    Represents callbacks step.after.rows ∧
      Cordis.PaperAccumulator.Step model step.target.rule step.target.actor
        (decode callbacks step.before.rows) (decode callbacks step.after.rows) := by
  have lifecycle : ¬ (step.target.rule = .insert ∨ step.target.rule = .retire ∨ step.target.rule = .remove) := by
    rcases forward with rule | rule | rule <;> simp [rule]
  obtain ⟨work, result, pending, event, acting, label, committed, output⟩ :=
    accepted_lifecycle_commit step ran projects lifecycle
  rw [event] at ordinary
  have labels := ordinary_commit_labels step.before.rows work.actor work.prepared result ordinary committed
  have cannotBegin : work.prepared.action ≠ .begin := by
    intro action
    have same := Option.some.inj (label.symm.trans (labels.2.1.mpr action))
    rcases forward with rule | rule | rule <;> simp [rule] at same
  have cannotLeave : work.prepared.action ≠ .leave := by
    intro action
    have same := Option.some.inj (label.symm.trans (labels.2.2.1.mpr action))
    rcases forward with rule | rule | rule <;> simp [rule] at same
  have cannotUnload : work.prepared.action ≠ .unload := by
    intro action
    have same := Option.some.inj (label.symm.trans (labels.2.2.2.mpr action))
    rcases forward with rule | rule | rule <;> simp [rule] at same
  obtain ⟨sourceRep, ⟨named, unique⟩, sourceOwned, sourceDisjoint, installed⟩ := preparedSource work pending
  rw [acting, output]
  by_cases aborts : work.prepared.action = .divert
  · obtain ⟨returned, _, _, visible, taken, _⟩ :=
      Cordis.PaperLiveLeave.saved_exit model callbacks host fresh step.before work .abort pending saved races
        aborts sourceRep named unique sourceOwned sourceDisjoint installed committed
    have selected : step.target.rule = .divert := by
      rw [returned] at label
      exact Option.some.inj label.symm
    rw [selected]
    exact ⟨visible, .of_exact taken (Cordis.PaperLiveRegistry.decode_normal _ _)⟩
  · have lands : work.prepared.action = .land := by
      cases action : work.prepared.action
      · exact False.elim (cannotBegin action)
      · rfl
      · exact False.elim (aborts action)
      · exact False.elim (cannotLeave action)
      · exact False.elim (cannotUnload action)
    obtain ⟨visible, retired, returned, taken, _⟩ := Cordis.PaperLiveForward.commit model callbacks host fresh
      step.before work pending saved races lands ordinary sourceRep represented owned disjoint named unique installed
      (Cordis.PaperLiveInterpretation.denotes model callbacks host fresh meaning) committed
    have rawLabel : Cordis.PaperLiveTrace.label (α := α)
        (.keyword (Cordis.PaperLiveLanding.outcomeLabel retired work.prepared)) =
        some (Cordis.PaperLiveLanding.outcomeRule retired work.prepared) := by
      cases retired with
      | true => rfl
      | false =>
        cases next : (work.prepared.next.getD Cordis.CoreRegistrySource.nil).isSome <;>
          simp [Cordis.PaperLiveLanding.outcomeLabel, Cordis.PaperLiveLanding.outcomeRule,
            Cordis.PaperLiveLanding.rule, Cordis.PaperLiveLanding.ruleName,
            Cordis.PaperLiveLanding.successor, next, Cordis.PaperLiveTrace.label]
    have selected := Option.some.inj (label.symm.trans ((congrArg Cordis.PaperLiveTrace.label returned).trans rawLabel))
    rw [selected]
    exact ⟨visible, taken⟩

omit [DecidableEq α] in
private theorem registry_with_failures {left right : Cordis.Calculus.Registry A A D D
    (Cordis.Stages.Inverse A A D) D} (same : registry (Cordis.PaperAccumulator.normalize left) = registry right) :
    ∃ adjusted, registry adjusted = registry left ∧ Cordis.PaperAccumulator.normalize adjusted = right := by
  let copyFailures (state : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D) :=
    fun name => (state name).map fun row => { row with failure := (right name).bind Cordis.Calculus.Fiber.failure }
  refine ⟨copyFailures left, ?_, ?_⟩
  · funext name
    cases atName : left name <;> simp [copyFailures, atName, fiber]
  have normalized : Cordis.PaperAccumulator.normalize (copyFailures left) =
      copyFailures (Cordis.PaperAccumulator.normalize left) := by
    funext name
    change ((copyFailures left name).map Cordis.PaperAccumulator.fiber) = _
    unfold copyFailures Cordis.PaperAccumulator.normalize
    rw [Option.map_map, Option.map_map]
    rfl
  have stack {a b : List (Cordis.Stages.Inverse A A D)} : a.map inverse = b.map inverse ↔ a = b := by
    have cancel (token : Cordis.Stages.Inverse A A D) : sourceInverse (inverse token) = token := by
      cases token <;> rfl
    constructor
    · intro eq
      simpa [List.map_map, Function.comp_def, cancel] using congrArg (List.map sourceInverse) eq
    · rintro rfl
      rfl
  have phaseEq {a b : Cordis.Calculus.Phase A A D (Cordis.Stages.Inverse A A D)} :
      phase a = phase b → a = b := by
    cases a <;> cases b <;> simp [phase, stack]
  rw [normalized]
  funext name
  have row := congrFun same name
  cases a : Cordis.PaperAccumulator.normalize left name <;> cases b : right name <;>
    simp [copyFailures, a, b] at row ⊢
  rename_i x y
  cases x with
  | mk compX parentX tableX retiredX phaseX =>
    cases y with
    | mk compY parentY tableY retiredY phaseY =>
      simp only [fiber, PaperCordis.Calculus.Fiber.mk.injEq] at row
      obtain ⟨compEq, rfl, rfl, rfl, pEq⟩ := row
      cases compX
      cases compY
      simp only [component, PaperCordis.Calculus.Component.mk.injEq] at compEq
      obtain ⟨rfl, rfl, rfl⟩ := compEq
      rw [phaseEq pEq]

omit [DecidableEq α] in
/-- The guarded prefix supplies ownership and disjointness on the decoded
implementation representative. Both properties ignore Unit entries and
the implementation's failure field. -/
private theorem normalized_cut_invariants
    (full : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (owned : PaperCordis.Safety.Owned (registry full))
    (disjoint : PaperCordis.WellFormed.Disjoint (registry full)) :
    Cordis.Safety.Owned (Cordis.PaperAccumulator.normalize full) ∧
      Cordis.WellFormed.Disjoint (Cordis.PaperAccumulator.normalize full) := by
  constructor
  · apply Cordis.PaperAccumulator.normalize_owned
    intro name row key present binding
    exact owned name (fiber row) key (by simp [present]) binding
  · apply Cordis.PaperAccumulator.normalize_disjoint
    intro first second left right foundLeft foundRight different key common
    exact disjoint first second (fiber left) (fiber right)
      (by simp [foundLeft]) (by simp [foundRight]) different key common

/-- Assemble a guarded trace whose full saved words can contain Unit
occurrences omitted by the implementation. Each cut is related to its
normalized representative and each unload compares the filtered stamped
word at that representative. -/
theorem guarded_of_normalized_cuts (model : Model) (paper : LivePaperProgram)
    (agrees : ProgramAgreement model.program paper)
    (respects : Cordis.PaperAccumulator.Respects model)
    {last : Nat}
    (visible : Nat → Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (rule : Nat → Cordis.Labeled.Rule) (actor : Nat → A)
    (initial : visible 0 = fun _ => none)
    (rootOnly : ∀ t, t < last → rule t = .insert →
      ∀ row, visible (t + 1) (actor t) = some row → row.parent = none)
    (aborted : Nat → Prop)
    (liftAbort : ∀ t, t < last → rule t ≠ .unload → aborted t → ∀ before,
      Cordis.PaperAccumulator.normalize before = visible t →
      ∃ next, Cordis.Labeled.Step model.program (rule t) (actor t) before next ∧
        Cordis.PaperAccumulator.normalize next = visible (t + 1))
    (ordinary : ∀ t, t < last → rule t ≠ .unload →
      Cordis.Safety.Owned (visible t) → Cordis.WellFormed.Disjoint (visible t) →
      Cordis.PaperAccumulator.Step model (rule t) (actor t) (visible t) (visible (t + 1)))
    (successful : ∀ t, t < last → rule t ≠ .unload → ¬ aborted t →
      Cordis.Safety.Owned (visible t) → Cordis.WellFormed.Disjoint (visible t) → ∀ before after,
      Cordis.PaperAccumulator.normalize before = visible t →
      Cordis.PaperAccumulator.normalize after = visible (t + 1) →
      Cordis.PaperTotal.Labeled.Step model (rule t) (actor t) before after →
      CommittedHeadsSucceed model (rule t) (actor t) before after)
    (cleanup : ∀ t, t < last → rule t = .unload →
      ∀ (prefixTrace : GuardedHistory.Trace paper t)
        (prefixFull : Nat → Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D),
      (∀ i, i ≤ t → prefixTrace.state i = registry (prefixFull i) ∧
        Cordis.PaperAccumulator.normalize (prefixFull i) = visible i) →
      (∀ i, i < t → prefixTrace.rule i = ruleLabel (rule i) ∧ prefixTrace.actor i = actor i) →
      let notes := prefixTrace.notes t
      let normalized := (notes.1, fun name => withoutUnits (notes.2 name))
      GuardedSuffix.SavedWordsAgree (registry (visible t)) normalized →
      GuardedSuffix.Unload (actor t) (registry (visible t)) normalized (registry (visible (t + 1)))) :
    ∃ (guarded : GuardedHistory.Trace paper last)
      (full : Nat → Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D),
      (∀ t, t ≤ last → guarded.state t = registry (full t) ∧
        Cordis.PaperAccumulator.normalize (full t) = visible t) ∧
      (∀ t, t < last → guarded.rule t = ruleLabel (rule t) ∧ guarded.actor t = actor t) := by
  have buildPrefix (length : Nat) (bounded : length ≤ last) :
      ∃ (guarded : GuardedHistory.Trace paper length) (full : Nat →
        Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D),
        (∀ t, t ≤ length → guarded.state t = registry (full t) ∧
          Cordis.PaperAccumulator.normalize (full t) = visible t) ∧
        (∀ t, t < length → guarded.rule t = ruleLabel (rule t) ∧ guarded.actor t = actor t) := by
    induction length with
    | zero =>
      refine ⟨⟨fun _ _ => none, fun _ => (fun _ => none, fun _ => []),
        fun _ => .lifecycle .begin .nil, rfl, rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩,
        fun _ _ => none, ?_, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
      intro t zero
      have eq : t = 0 := by omega
      subst t
      rw [initial]
      exact ⟨rfl, rfl⟩
    | succ length ih =>
      obtain ⟨guarded, full, states, labels⟩ := ih (by omega)
      obtain ⟨atCut, normalized⟩ := states length (Nat.le_refl _)
      have recorded : GuardedSuffix.SavedWordsAgree (registry (full length)) (guarded.notes length) := by
        rw [← atCut]
        exact guarded.projects length (Nat.le_refl _)
      have invariant := guarded.ownership length (Nat.le_refl _)
      rw [atCut] at invariant
      have live := normalized_cut_invariants (full length) invariant.1 invariant.2
      rw [normalized] at live
      have step : ∃ next event,
          Cordis.PaperAccumulator.normalize next = visible (length + 1) ∧
          GuardedHistory.eventRule event = ruleLabel (rule length) ∧ Vestigial.eventActor event = actor length ∧
          GuardedSuffix.Transition paper (guarded.notes length) event (registry (full length)) (registry next) := by
        by_cases unload : rule length = .unload
        · have known := normalized_saved_words_agree (full length) (guarded.notes length) recorded
          rw [normalized] at known
          have taken := cleanup length (by omega) unload guarded full states labels known
          rw [← normalized] at taken
          obtain ⟨next, tracked, visibleNext⟩ :=
            lift_normalized_unload (full length) (actor length) (guarded.notes length) _ recorded taken
          obtain ⟨adjusted, same, output⟩ := registry_with_failures visibleNext
          exact ⟨adjusted, .lifecycle .unload (actor length), output,
            by rw [unload]; rfl, rfl, same.symm ▸ tracked⟩
        · have lifted : ∃ next, Cordis.Labeled.Step model.program (rule length) (actor length) (full length) next ∧
              Cordis.PaperAccumulator.normalize next = visible (length + 1) := by
            by_cases abortedHere : aborted length
            · exact liftAbort length (by omega) unload abortedHere _ normalized
            · have taken := ordinary length (by omega) unload live.1 live.2
              rw [← normalized] at taken
              obtain ⟨next, native, visibleNext⟩ := Cordis.PaperAccumulator.lift_step respects taken
              exact ⟨next, native_of_total native
                (successful length (by omega) unload abortedHere live.1 live.2 _ _ normalized visibleNext native), visibleNext⟩
          obtain ⟨next, nativeStep, visibleNext⟩ := lifted
          have root : rule length = .insert → ∀ row, next (actor length) = some row → row.parent = none := by
            intro inserted row found
            apply rootOnly length (by omega) inserted (Cordis.PaperAccumulator.fiber row)
            rw [← visibleNext]
            simp [Cordis.PaperAccumulator.normalize, found]
          have nextStep := transition_of_native_step agrees nativeStep (guarded.notes length) root recorded
            (fun impossible => False.elim (unload impossible))
          exact ⟨next, eventAt (rule length) (actor length) next, visibleNext, nextStep⟩
      obtain ⟨next, event, visibleNext, labeled, acting, took⟩ := step
      have nextStep : GuardedSuffix.Step paper event (length + 1) (guarded.state length) (guarded.notes length)
          (registry next) (Vestigial.noteStep (guarded.state length) (registry next) (Vestigial.eventActor event)
            (length + 1) (guarded.notes length)) := ⟨atCut.symm ▸ took, rfl⟩
      refine ⟨guarded.extendAt (Nat.le_refl _) nextStep, fun t => if t ≤ length then full t else next, ?_, ?_⟩
      · intro t atMost
        by_cases earlier : t ≤ length
        · simpa only [GuardedHistory.Trace.extendAt, if_pos earlier] using states t earlier
        · have eq : t = length + 1 := by omega
          subst t
          simpa only [GuardedHistory.Trace.extendAt, if_neg earlier] using
            (show registry next = registry next ∧ Cordis.PaperAccumulator.normalize next = visible (length + 1)
              from ⟨rfl, visibleNext⟩)
      · intro t atMost
        by_cases earlier : t < length
        · simpa only [GuardedHistory.Trace.rule, GuardedHistory.Trace.actor, GuardedHistory.Trace.extendAt,
            if_pos earlier] using labels t earlier
        · have eq : t = length := by omega
          subst t
          simpa only [GuardedHistory.Trace.rule, GuardedHistory.Trace.actor, GuardedHistory.Trace.extendAt,
            if_neg earlier] using And.intro labeled acting
  exact buildPrefix last (Nat.le_refl _)

/-- Assemble one companion trace for the accepted records of an ordinary
source history. The records fix the cut indices, rules, actors and raw
snapshots. Each unload is justified on those snapshots by its guarded
interpretation. -/
theorem guarded_from_accepted_records {host : Cordis.PaperStepExecution.Host α World}
    {fresh : D} {world : World} {after : Snapshot α World}
    {events : List (Cordis.PaperLiveHistory.Label α)} {steps : List (RecordedStep α World)}
    (history : AcceptedRecords host fresh (.idle [] world) events steps after)
    (ordinary : ∀ event ∈ events, Ordinary event)
    (callbacks : Callbacks α) (model : Model)
    (paper : LivePaperProgram) (agrees : ProgramAgreement model.program paper)
    (respects : Cordis.PaperAccumulator.Respects model)
    (meaning : Cordis.PaperLiveInterpretation.PreparedStages model callbacks host fresh)
    (beginSource : ∀ step ∈ steps, step.target.rule = .begin →
      ∀ work, step.before.pending = some work → Cordis.PaperLiveInactive.Holds work.source)
    (leaveSource : ∀ step ∈ steps, step.target.rule = .leave →
      ∀ work, step.before.pending = some work →
        Cordis.Safety.Owned (decode callbacks work.source) ∧
        Cordis.WellFormed.Disjoint (decode callbacks work.source) ∧ Cordis.PaperLiveTrace.Installed work)
    (forwardSource : ∀ step ∈ steps,
      (step.target.rule = .iter ∨ step.target.rule = .finish ∨ step.target.rule = .divert) →
      ∀ work, step.before.pending = some work →
        Cordis.Safety.Owned (decode callbacks work.source) ∧
        Cordis.WellFormed.Disjoint (decode callbacks work.source) ∧ Cordis.PaperLiveTrace.Installed work)
    (inputs : ∀ middle following seen event rest, events = seen ++ event :: rest →
      Cordis.PaperLiveHistory.History host fresh (.idle [] world) seen middle →
      Cordis.PaperLiveHistory.Event host fresh middle event following →
      Represents callbacks middle.rows ∧ ∀ work, middle.pending = some work →
        Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source)
    (allocates : ∀ world, (host.forward.allocate world).1.truthy = true)
    (distinct : ∀ child first second token, recordedBirthIdentityAt steps child first = some token →
      recordedBirthIdentityAt steps child second = some token → first = second)
    (compares : ∀ (token : D) (current : Option D), token.truthy = true →
      (host.inverse.identical token (current.getD (.scalar .nil)) = true ↔ current = some token))
    (inverseCallbacks : ∀ step ∈ steps, step.target.rule = .unload →
      ∀ work, step.before.pending = some work →
      ∀ stack, Cordis.PaperStepExecution.freeze work.source work.actor (.scalar .nil) fresh =
        some (.accumulate work.actor stack) →
      ReachedInverseCallbacks host.inverse callbacks step.before.rows stack [] work.world) :
    ∃ (guarded : GuardedHistory.Trace paper steps.length)
      (full : Nat → Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D),
      Cordis.PaperAccumulator.normalize (full steps.length) = decode callbacks after.rows ∧
      (∀ t, t ≤ steps.length → guarded.state t = registry (full t)) ∧
      ∀ t (_ : t < steps.length),
        Cordis.PaperAccumulator.normalize (full t) = decode callbacks steps[t].before.rows ∧
        Cordis.PaperAccumulator.normalize (full (t + 1)) = decode callbacks steps[t].after.rows ∧
        guarded.rule t = ruleLabel steps[t].target.rule ∧ guarded.actor t = steps[t].target.actor := by
  obtain ⟨rows, start, finish, cuts⟩ := history.registry_cuts ordinary
  have checkedInputs (step : RecordedStep α World) (member : step ∈ steps) :
      Represents callbacks step.before.rows ∧ ∀ work, step.before.pending = some work →
        Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source := by
    obtain ⟨i, within, rfl⟩ := List.mem_iff_getElem.mp member
    obtain ⟨eventsBefore, rest, joined, prefixRun⟩ := history.before_record i within
    obtain ⟨_, executed, _, _, _⟩ := history.source_event
      (by simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle])
      (by simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle])
      steps[i] (List.getElem_mem within)
    exact inputs _ _ eventsBefore _ rest joined prefixRun.live executed
  have represented step member := (checkedInputs step member).1
  let actor (i : Nat) := ((steps[i]?).map (fun step => step.target.actor)).getD .nil
  let rule (i : Nat) := ((steps[i]?).map (fun step => step.target.rule)).getD .begin
  let state (i : Nat) := decode callbacks (rows i)
  have acting (t : Nat) (bounded : t < steps.length) : actor t = steps[t].target.actor := by
    simp [actor, List.getElem?_eq_getElem bounded]
  have labeled (t : Nat) (bounded : t < steps.length) : rule t = steps[t].target.rule := by
    simp [rule, List.getElem?_eq_getElem bounded]
  have initial : state 0 = fun _ => none := by
    unfold state
    rw [start]
    funext name
    simp [Snapshot.idle, Cordis.PaperLiveRegistry.decode, Cordis.PaperInverseExecution.findRow]
  have rootOnly t (bounded : t < steps.length) (inserted : rule t = .insert) row
      (present : state (t + 1) (actor t) = some row) : row.parent = none := by
    obtain ⟨_, ran, projects, _, _⟩ := history.source_event
      (by simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle])
      (by simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle])
      steps[t] (List.getElem_mem bounded)
    rw [labeled t bounded] at inserted
    obtain ⟨declaration, fromInsert⟩ := source_of_insertion
      (name := steps[t].target.actor) (by simpa only [← inserted] using projects)
    rw [fromInsert] at ran
    obtain ⟨_, _, installed⟩ := Cordis.PaperLiveRoot.insert_state callbacks _ _ _ declaration
      (represented steps[t] (List.getElem_mem bounded)) (accepted_insertion ran)
    have certificate := congrFun installed steps[t].target.actor
    rw [Cordis.Calculus.put_self] at certificate
    rw [show state (t + 1) = decode callbacks steps[t].after.rows from congrArg (decode callbacks) (cuts t bounded).2,
      acting t bounded, certificate] at present
    cases Option.some.inj present
    rfl
  have forwardInfo (step : RecordedStep α World) (member : step ∈ steps)
      (forward : step.target.rule = .iter ∨ step.target.rule = .finish ∨ step.target.rule = .divert)
      work (pending : step.before.pending = some work) :
      Represents callbacks work.source ∧ Cordis.PaperLiveTrace.Named work.source ∧
        Cordis.Safety.Owned (decode callbacks work.source) ∧
        Cordis.WellFormed.Disjoint (decode callbacks work.source) ∧ Cordis.PaperLiveTrace.Installed work := by
    obtain ⟨rep, named⟩ := (checkedInputs step member).2 work pending
    exact ⟨rep, named, forwardSource step member forward work pending⟩
  have forwardRule {rule : Cordis.Labeled.Rule} (notUnload : rule ≠ .unload) (notBegin : rule ≠ .begin)
      (notLeave : rule ≠ .leave) (notCommand : ¬ (rule = .insert ∨ rule = .retire ∨ rule = .remove)) :
      rule = .iter ∨ rule = .finish ∨ rule = .divert := by
    cases rule <;> simp_all
  let aborted (t : Nat) : Prop := ∃ bounded : t < steps.length,
    (steps[t].target.rule = .iter ∨ steps[t].target.rule = .finish ∨ steps[t].target.rule = .divert) ∧
    ∃ work, steps[t].before.pending = some work ∧ work.prepared.action = .divert
  obtain ⟨guarded, full, states, labels⟩ :=
    guarded_of_normalized_cuts model paper agrees respects state rule actor initial rootOnly aborted
      (fun t bounded _ abortedHere prior priorRep => by
        obtain ⟨_, forward, expectedWork, expectedPending, aborts⟩ := abortedHere
        have member := List.getElem_mem bounded (l := steps)
        obtain ⟨seen, ran, projects, saved, races⟩ := history.source_event
          (by simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle])
          (by simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle]) steps[t] member
        have notCommand : ¬ (steps[t].target.rule = .insert ∨ steps[t].target.rule = .retire ∨
            steps[t].target.rule = .remove) := by
          rcases forward with eq | eq | eq <;> simp [eq]
        obtain ⟨work, result, pending, event, actingWork, label, committed, output⟩ :=
          accepted_lifecycle_commit steps[t] ran projects notCommand
        have same := Option.some.inj (expectedPending.symm.trans pending)
        subst expectedWork
        have source := forwardInfo steps[t] member forward
        obtain ⟨returned, next, native, normalized⟩ := lift_accepted_abort (model := model) respects steps[t] work
          result pending aborts saved races (source work pending) committed prior
          (priorRep.trans (congrArg (decode callbacks) (cuts t bounded).1))
        have diverts : steps[t].target.rule = .divert := by
          rw [returned] at label
          exact Option.some.inj label.symm
        refine ⟨next, ?_, ?_⟩
        · rw [labeled t bounded, acting t bounded, diverts, actingWork]
          exact native
        · exact normalized.trans (congrArg (decode callbacks) (output.symm.trans (cuts t bounded).2.symm)))
      (fun t bounded notUnload owned disjoint => by
        rw [labeled t bounded, acting t bounded]
        have endpoints := cuts t bounded
        change Cordis.PaperAccumulator.Step model _ _ (decode callbacks (rows t)) (decode callbacks (rows (t + 1)))
        rw [endpoints.1, endpoints.2]
        have member := List.getElem_mem bounded (l := steps)
        obtain ⟨seen, ran, projects, saved, races⟩ := history.source_event
          (by simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle])
          (by simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle]) steps[t] member
        by_cases command : steps[t].target.rule = .insert ∨ steps[t].target.rule = .retire ∨
            steps[t].target.rule = .remove
        · exact .of_exact (accepted_command_step steps[t] ran projects (represented steps[t] member) command).2
            (Cordis.PaperLiveRegistry.decode_normal _ _)
        · by_cases begins : steps[t].target.rule = .begin
          · have taken := (accepted_begin_step (model := model) steps[t] ran projects begins (ordinary _ seen)
              saved races (represented steps[t] member) (fun work pending => by
                obtain ⟨rep, named⟩ := (checkedInputs steps[t] member).2 work pending
                exact ⟨rep, named, beginSource steps[t] member begins work pending⟩)).2
            rw [begins]
            exact .of_exact taken (Cordis.PaperLiveRegistry.decode_normal _ _)
          · by_cases leaves : steps[t].target.rule = .leave
            · have taken := (accepted_leave_step (model := model) steps[t] ran projects leaves (ordinary _ seen)
                saved races (fun work pending => by
                  obtain ⟨rep, named⟩ := (checkedInputs steps[t] member).2 work pending
                  exact ⟨rep, named, leaveSource steps[t] member leaves work pending⟩)).2
              rw [leaves]
              exact .of_exact taken (Cordis.PaperLiveRegistry.decode_normal _ _)
            · have forward := forwardRule (by simpa only [labeled t bounded] using notUnload) begins leaves command
              have source := forwardInfo steps[t] member forward
              exact (accepted_forward_step meaning steps[t] ran projects forward (ordinary _ seen)
                saved races (represented steps[t] member)
                (by simpa only [state, endpoints.1] using owned)
                (by simpa only [state, endpoints.1] using disjoint) source).2)
      (fun t bounded notUnload notAborted owned disjoint prior next priorRep nextRep taken => by
        rw [labeled t bounded, acting t bounded] at taken ⊢
        by_cases forward : steps[t].target.rule = .iter ∨ steps[t].target.rule = .finish ∨
            steps[t].target.rule = .divert
        · have member := List.getElem_mem bounded (l := steps)
          obtain ⟨seen, ran, projects, saved, races⟩ := history.source_event
            (by simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle])
            (by simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle]) steps[t] member
          have notCommand : ¬ (steps[t].target.rule = .insert ∨ steps[t].target.rule = .retire ∨
              steps[t].target.rule = .remove) := by
            rcases forward with eq | eq | eq <;> simp [eq]
          obtain ⟨work, result, pending, event, actingWork, label, committed, _⟩ :=
            accepted_lifecycle_commit steps[t] ran projects notCommand
          have clean : work.prepared.error = none := by simpa only [event] using ordinary _ seen
          have realBefore := priorRep.trans (congrArg (decode callbacks) (cuts t bounded).1)
          have notAbort : work.prepared.action ≠ .divert :=
            fun eq => notAborted ⟨bounded, forward, work, pending, eq⟩
          have labels := ordinary_commit_labels _ _ _ _ clean committed
          have lands : work.prepared.action = .land := by
            cases action : work.prepared.action
            · have same := Option.some.inj (label.symm.trans (labels.2.1.mpr action))
              rcases forward with eq | eq | eq <;> simp [eq] at same
            · rfl
            · exact False.elim (notAbort action)
            · have same := Option.some.inj (label.symm.trans (labels.2.2.1.mpr action))
              rcases forward with eq | eq | eq <;> simp [eq] at same
            · have same := Option.some.inj (label.symm.trans (labels.2.2.2.mpr action))
              rcases forward with eq | eq | eq <;> simp [eq] at same
          have source := forwardInfo steps[t] member forward
          obtain ⟨sourceRep, named, _, _, installed⟩ := source work pending
          have onVisible := prepared_landing_succeeds meaning steps[t].before work pending saved races lands clean
            sourceRep (represented steps[t] member) named installed
            (by simpa only [state, (cuts t bounded).1] using owned)
            (by simpa only [state, (cuts t bounded).1] using disjoint)
          intro _
          rw [actingWork]
          apply lifted_landing_succeeds model respects
          simpa only [realBefore] using onVisible
        · intro reaches
          exact False.elim (forward (reaches.imp id (Or.imp id And.left))))
      (fun t bounded unloads prefixTrace prefixFull matched tags recorded => by
        have member := List.getElem_mem bounded (l := steps)
        have unloading : steps[t].target.rule = .unload := (labeled t bounded).symm.trans unloads
        obtain ⟨seen, ran, projects, saved, races⟩ := history.source_event
          (by simp [Cordis.PaperHostTrace.SavedPreparation, Snapshot.idle])
          (by simp [Cordis.PaperHostTrace.PendingRetirements, Snapshot.idle]) steps[t] member
        obtain ⟨work, result, pending, event, actingWork, label, committed, output⟩ :=
          accepted_lifecycle_commit steps[t] ran projects (by simp [unloading])
        have clean : work.prepared.error = none := by simpa only [event] using ordinary _ seen
        have action := (ordinary_commit_labels _ _ _ _ clean committed).2.2.2.mp
          (label.trans (congrArg some unloading))
        obtain ⟨sourceRep, named⟩ := (checkedInputs steps[t] member).2 work pending
        let notes := ((prefixTrace.notes t).1, fun name => withoutUnits ((prefixTrace.notes t).2 name))
        have operands := history.guarded_unload_operands ordinary inputs bounded prefixTrace prefixFull
          rows start (by
            intro i inside
            have within : i < steps.length := Nat.lt_of_le_of_lt inside bounded
            exact ⟨(matched i inside).1, (matched i inside).2, (cuts i within).1.symm ▸
              represented steps[i] (List.getElem_mem within)⟩)
          cuts (fun i earlier within => by simpa only [labeled i within, acting i within] using tags i earlier)
          (fun i _ within prior priorPending _ => (checkedInputs steps[i] (List.getElem_mem within)).2 prior priorPending)
          work pending action clean sourceRep named
          allocates distinct compares (inverseCallbacks steps[t] member unloading work pending)
        have visibleRecorded : GuardedSuffix.SavedWordsAgree (registry (decode callbacks steps[t].before.rows)) notes := by
          simpa only [state, (cuts t bounded).1] using recorded
        have taken := (scheduled_unload_birth_transition callbacks work pending saved races result action clean
          sourceRep (represented steps[t] member) named.2 named.1 notes
          visibleRecorded operands committed).2.2.2
        change GuardedSuffix.Unload (actor t) (registry (decode callbacks (rows t))) notes
          (registry (decode callbacks (rows (t + 1))))
        rw [acting t bounded, actingWork, (cuts t bounded).1, (cuts t bounded).2, output]
        exact taken)
  refine ⟨guarded, full, (states steps.length (Nat.le_refl _)).2.trans (congrArg (decode callbacks) finish),
    fun t bounded => (states t bounded).1, ?_⟩
  intro t bounded
  obtain ⟨first, second⟩ := cuts t bounded
  obtain ⟨ruleEq, actorEq⟩ := labels t bounded
  exact ⟨(states t (Nat.le_of_lt bounded)).2.trans (congrArg (decode callbacks) first),
    (states (t + 1) bounded).2.trans (congrArg (decode callbacks) second),
    ruleEq.trans (congrArg ruleLabel (labeled t bounded)), actorEq.trans (acting t bounded)⟩

/-- An aligned guarded cut has exactly the bindings read by the raw
registry, including absence. Accumulator normalization affects only
the saved word and control representation. -/
theorem guarded_cut_binding (callbacks : Callbacks α) (rows : Cordis.RealmSource.Rows α)
    (represented : Represents callbacks rows)
    (full : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (visible : Cordis.PaperAccumulator.normalize full = decode callbacks rows)
    (owner key : A) :
    PaperCordis.StageRecovery.tableAt (registry full) owner key =
      Cordis.PaperReplayFactor.bindingAt rows owner key := by
  have normalized : Cordis.StageRecovery.tableAt (Cordis.PaperAccumulator.normalize full) owner key =
      Cordis.StageRecovery.tableAt full owner key := by
    cases found : full owner <;>
      simp [Cordis.PaperAccumulator.normalize, Cordis.PaperAccumulator.fiber, Cordis.StageRecovery.tableAt, found]
  rw [registry_tableAt, ← normalized, visible]
  exact (Cordis.PaperLiveRegistry.tables callbacks rows represented owner key).symm

omit [DecidableEq α] in
/-- Eq. (62) only reads fields shared by the guarded and normalized
implementation registry. In particular, dropping unit captures preserves
the support equation on the actual source rows. -/
theorem normalized_support_solution (full : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (set : A → Prop) :
    PaperCordis.SupportAtQuiescence.Solution (registry full) set ↔
      Cordis.SupportAtQuiescence.Solution (Cordis.PaperAccumulator.normalize full) set := by
  unfold PaperCordis.SupportAtQuiescence.Solution Cordis.SupportAtQuiescence.Solution
  apply forall_congr'
  intro name
  apply iff_congr Iff.rfl
  constructor
  · rintro ⟨entry, found, live, parent, needs⟩
    obtain ⟨row, present, rfl⟩ := Option.map_eq_some_iff.mp found
    refine ⟨Cordis.PaperAccumulator.fiber row, by simp [Cordis.PaperAccumulator.normalize, present], live, parent, ?_⟩
    intro key required
    obtain ⟨owner, supplier, supplied, member, declared⟩ := needs key required
    obtain ⟨source, sourceAt, rfl⟩ := Option.map_eq_some_iff.mp supplied
    exact ⟨owner, Cordis.PaperAccumulator.fiber source,
      by simp [Cordis.PaperAccumulator.normalize, sourceAt], member, declared⟩
  · rintro ⟨entry, found, live, parent, needs⟩
    obtain ⟨row, present, rfl⟩ := Option.map_eq_some_iff.mp found
    refine ⟨fiber row, by simp [present], live, parent, ?_⟩
    intro key required
    obtain ⟨owner, supplier, supplied, member, declared⟩ := needs key required
    obtain ⟨source, sourceAt, rfl⟩ := Option.map_eq_some_iff.mp supplied
    exact ⟨owner, fiber source, by simp [sourceAt], member, declared⟩

omit [DecidableEq α] in
/-- Restricted dependency acyclicity can be read at the visible cut.
Accumulator normalization preserves declarations, retirement and view presence. -/
theorem normalized_support_dependencies
    (full : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D) :
    PaperCordis.Results.UninstalledSupportDependencies (registry (Cordis.PaperAccumulator.normalize full)) =
      PaperCordis.Results.UninstalledSupportDependencies (registry full) := by
  have installed (name : A) :
      PaperCordis.Results.SupportInstalled (registry (Cordis.PaperAccumulator.normalize full)) name ↔
        PaperCordis.Results.SupportInstalled (registry full) name := by
    cases present : full name with
    | none => simp [PaperCordis.Results.SupportInstalled, Cordis.PaperAccumulator.normalize, present]
    | some row =>
      simp [PaperCordis.Results.SupportInstalled, Cordis.PaperAccumulator.normalize, present, fiber,
        Cordis.PaperAccumulator.fiber, phase_committed]
  funext provider consumer
  apply propext
  cases supplies : full provider <;> cases demands : full consumer <;>
    simp [PaperCordis.Results.UninstalledSupportDependencies, PaperCordis.Progress.Depends,
      Cordis.PaperAccumulator.normalize, supplies, demands, installed, fiber, Cordis.PaperAccumulator.fiber]

/-- The support theorem concludes on the live implementation's row reader
and uses only the guarded history, the row representation, quiescence,
total provisions, and restricted acyclicity. -/
theorem guarded_cut_runtime_support
    {paper : LivePaperProgram} {last : Nat} (trace : GuardedHistory.Trace paper last)
    (callbacks : Callbacks α) (rows : Cordis.RealmSource.Rows α) (represented : Represents callbacks rows)
    (full : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (visible : Cordis.PaperAccumulator.normalize full = decode callbacks rows)
    (endpoint : trace.state last = registry full)
    (quiet : Cordis.Progress.Quiet (decode callbacks rows))
    (total : Cordis.PaperLiveSupport.TotalProvision rows)
    (acyclic : PaperCordis.FiniteOrder.Acyclic
      (PaperCordis.Results.UninstalledSupportDependencies (registry (decode callbacks rows)))) :
    WellFounded (PaperCordis.Results.SupportConsults (trace.state last)) ∧
      Cordis.PaperLiveSupport.Solution rows (Cordis.PaperLiveSupport.Active rows) ∧
      ∀ set, Cordis.PaperLiveSupport.Solution rows set → set = Cordis.PaperLiveSupport.Active rows := by
  have quietNormalized : Cordis.Progress.Quiet (Cordis.PaperAccumulator.normalize full) :=
    visible.symm ▸ quiet
  have quietFull : Cordis.Progress.Quiet full := by
    intro name row found
    have rowAt : Cordis.PaperAccumulator.normalize full name = some (Cordis.PaperAccumulator.fiber row) := by
      simp [Cordis.PaperAccumulator.normalize, found]
    have settled := quietNormalized name _ rowAt
    cases status : row.phase <;>
      simp [Cordis.PaperAccumulator.fiber, Cordis.PaperAccumulator.phase, status] at settled ⊢ <;> exact settled
  have totalNormalized : Cordis.SupportAtQuiescence.TotalProvision (Cordis.PaperAccumulator.normalize full) :=
    visible.symm ▸ (Cordis.PaperLiveSupport.total_provision_iff callbacks rows represented).mp total
  have totalFull : PaperCordis.SupportAtQuiescence.TotalProvision (registry full) := by
    intro name row found active key
    obtain ⟨source, sourceAt, rfl⟩ := Option.map_eq_some_iff.mp found
    exact totalNormalized name (Cordis.PaperAccumulator.fiber source)
      (by simp [Cordis.PaperAccumulator.normalize, sourceAt])
      (by simpa [Cordis.PaperAccumulator.fiber, fiber, phase_available] using active) key
  have acyclicFull : PaperCordis.FiniteOrder.Acyclic (PaperCordis.Results.UninstalledSupportDependencies (registry full)) := by
    rwa [← visible, normalized_support_dependencies] at acyclic
  obtain ⟨order, fixed, unique⟩ := SupportLinearization.guarded_support_active trace
    (endpoint.symm ▸ acyclicFull) (endpoint.symm ▸ (quiet_iff full).mpr quietFull) (endpoint.symm ▸ totalFull)
  rw [endpoint] at fixed unique
  have activeMeaning : PaperCordis.SupportAtQuiescence.Active (registry full) = Cordis.PaperLiveSupport.Active rows := by
    funext name
    apply propext
    rw [Cordis.PaperLiveSupport.active_iff callbacks rows represented, ← visible]
    constructor
    · rintro ⟨row, found, active⟩
      obtain ⟨source, sourceAt, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨Cordis.PaperAccumulator.fiber source, by simp [Cordis.PaperAccumulator.normalize, sourceAt],
        by simpa [Cordis.PaperAccumulator.fiber, fiber, phase_available] using active⟩
    · rintro ⟨row, found, active⟩
      obtain ⟨source, sourceAt, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨fiber source, by simp [sourceAt],
        by simpa [Cordis.PaperAccumulator.fiber, fiber, phase_available] using active⟩
  rw [activeMeaning] at fixed unique
  have sourceMeaning (set : A → Prop) : PaperCordis.SupportAtQuiescence.Solution (registry full) set ↔
      Cordis.PaperLiveSupport.Solution rows set := by
    rw [normalized_support_solution, visible, Cordis.PaperLiveSupport.solution_iff callbacks rows represented]
  exact ⟨order, (sourceMeaning _).mp fixed, fun set solution => unique set ((sourceMeaning set).mpr solution)⟩

/-- The implementation's actual quiet query suffices on represented
ordinary rows satisfying its naming and installed-view contracts. -/
theorem guarded_cut_runtime_support_of_quiet_query
    {paper : LivePaperProgram} {last : Nat} (trace : GuardedHistory.Trace paper last)
    (callbacks : Callbacks α) (rows : Cordis.RealmSource.Rows α) (represented : Represents callbacks rows)
    (full : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (visible : Cordis.PaperAccumulator.normalize full = decode callbacks rows)
    (endpoint : trace.state last = registry full)
    (names : ∀ pair ∈ rows, pair.1 ≠ .nil) (unique : (rows.map Prod.fst).Nodup)
    (views : Cordis.PaperLiveCommitments.Holds rows)
    (clean : Cordis.PaperTotal.Clean (decode callbacks rows))
    (quiet : Cordis.PaperLiveQuiet.executeQuiet Cordis.RealmSourceInputs.core rows = some true)
    (total : Cordis.PaperLiveSupport.TotalProvision rows)
    (acyclic : PaperCordis.FiniteOrder.Acyclic
      (PaperCordis.Results.UninstalledSupportDependencies (registry (decode callbacks rows)))) :
    WellFounded (PaperCordis.Results.SupportConsults (trace.state last)) ∧
      Cordis.PaperLiveSupport.Solution rows (Cordis.PaperLiveSupport.Active rows) ∧
      ∀ set, Cordis.PaperLiveSupport.Solution rows set → set = Cordis.PaperLiveSupport.Active rows := by
  obtain ⟨owned, disjoint⟩ := trace.ownership last (Nat.le_refl _)
  rw [endpoint] at owned disjoint
  have sourceOwned : Cordis.Safety.Owned full := by
    intro name row key found bound
    exact owned name (fiber row) key (by simp [found]) bound
  have sourceDisjoint : Cordis.WellFormed.Disjoint full := by
    intro a b first second firstAt secondAt different key
    exact disjoint a b (fiber first) (fiber second) (by simp [firstAt]) (by simp [secondAt]) different key
  have settled := (Cordis.PaperLiveQuiet.quiet callbacks rows represented names unique
    (visible ▸ Cordis.PaperAccumulator.normalize_owned sourceOwned)
    (visible ▸ Cordis.PaperAccumulator.normalize_disjoint sourceDisjoint)
    (fun actor row entry found parsed active => by
      have view := views actor row entry found parsed
      have installed : Cordis.PaperLiveCurrent.InstalledView row entry ∧ (entry.committed.map Prod.fst).Nodup := by
        simpa [Cordis.PaperLiveCommitments.ViewAt, active] using view
      exact installed.1)).mp quiet
  exact guarded_cut_runtime_support trace callbacks rows represented full visible endpoint
    ((Cordis.PaperLiveQuiet.ordinary _ clean).mp settled) total acyclic

/-- Transport a pointwise comparison under a common name permutation from
the two guarded cuts to the actual bindings read by each runtime. -/
theorem guarded_cut_comparison_to_runtime (callbacks : Callbacks α)
    (leftRows rightRows : Cordis.RealmSource.Rows α)
    (leftRep : Represents callbacks leftRows) (rightRep : Represents callbacks rightRows)
    (left right : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (leftVisible : Cordis.PaperAccumulator.normalize left = decode callbacks leftRows)
    (rightVisible : Cordis.PaperAccumulator.normalize right = decode callbacks rightRows)
    (names : PaperCordis.Renaming.Permutation A) (observe : A → D → D → Prop)
    (related : ∀ owner key, PaperCordis.Iterators.OptionRel (observe key)
      (PaperCordis.StageRecovery.tableAt (registry left) owner key)
      (PaperCordis.StageRecovery.tableAt (registry right) (names.toFun owner) key)) :
    ∀ owner key, PaperCordis.Iterators.OptionRel (observe key)
      (Cordis.PaperReplayFactor.bindingAt leftRows owner key)
      (Cordis.PaperReplayFactor.bindingAt rightRows (names.toFun owner) key) := by
  intro owner key
  rw [← guarded_cut_binding callbacks leftRows leftRep left leftVisible owner key,
    ← guarded_cut_binding callbacks rightRows rightRep right rightVisible (names.toFun owner) key]
  exact related owner key

/-- Matching raw and typed captured inverses. Binding inverses must
preserve the value interpretation at their reached key. A retirement
must retain its original name and stamp. -/
inductive InterpretedCapture {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    (interpret : ∀ key, D → Option (V key)) :
    BirthCapture → IncarnationReplay.Capture A A (PaperCordis.TypedRegistry.Scalar ops) → Prop
  | unit (stamp : Nat) : InterpretedCapture interpret ⟨.unit, stamp⟩ ⟨.unit, stamp⟩
  | restrict (owner key : A) (stamp : Nat) :
      InterpretedCapture interpret ⟨.restrict owner key, stamp⟩ ⟨.restrict owner key, stamp⟩
  | retire (child : A) (stamp : Nat) :
      InterpretedCapture interpret ⟨.retire child, stamp⟩ ⟨.retire child, stamp⟩
  | operate (owner key : A) (stamp : Nat) (raw : D → D) (typed : V key → Option (V key))
      (agrees : ∀ datum value, interpret key datum = some value →
        ∃ restored, typed value = some restored ∧ interpret key (raw datum) = some restored) :
      InterpretedCapture interpret ⟨.operate owner key raw, stamp⟩
        ⟨PaperCordis.TypedRegistry.encodeInverse ops (.operate owner key typed), stamp⟩

/-- For aligned captured words, guarded replay preserves interpretation
at every bound key. The live stamp test changes retirement flags alone;
restriction removes the same binding and operation uses its key's law. -/
theorem guarded_replay_preserves_typed_tables
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    (interpret : ∀ key, D → Option (V key))
    (rawLive typedLive : A → Option Nat)
    {rawWord : List BirthCapture}
    {typedWord : List (IncarnationReplay.Capture A A (PaperCordis.TypedRegistry.Scalar ops))}
    (words : PaperCordis.ObservationLifting.ListRelated (InterpretedCapture interpret) rawWord typedWord)
    (raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D)
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D) :
    let related := fun key datum scalar => ∃ value, interpret key datum = some value ∧
      scalar = PaperCordis.TypedCoeffectReplay.pack key value
    (∀ owner key, PaperCordis.Iterators.OptionRel (related key)
      (PaperCordis.StageRecovery.tableAt raw owner key)
      (PaperCordis.StageRecovery.tableAt typed owner key)) →
    ∀ owner key, PaperCordis.Iterators.OptionRel (related key)
      (PaperCordis.StageRecovery.tableAt (IncarnationReplay.replay rawLive rawWord raw) owner key)
      (PaperCordis.StageRecovery.tableAt (IncarnationReplay.replay typedLive typedWord typed) owner key) := by
  dsimp only
  induction words generalizing raw typed with
  | nil => exact id
  | cons head _ later =>
    intro aligned
    simp only [IncarnationReplay.replay]
    apply later
    intro owner key
    cases head with
    | unit => exact aligned owner key
    | restrict holder selected stamp =>
      simp only [IncarnationReplay.Capture.apply, PaperCordis.StageRecovery.tableAt_restrict]
      split <;> first | trivial | exact aligned owner key
    | retire child stamp =>
      simp only [IncarnationReplay.Capture.apply]
      split <;> split <;> simpa only [PaperCordis.StageRecovery.tableAt_retire] using aligned owner key
    | operate holder selected stamp rawInverse typedInverse agrees =>
      simp only [IncarnationReplay.Capture.apply, PaperCordis.TypedRegistry.encodeInverse,
        PaperCordis.StageRecovery.tableAt_operate]
      by_cases acts : owner = holder ∧ key = selected
      · obtain ⟨ownerEq, keyEq⟩ := acts
        subst owner
        subst key
        have atKey := aligned holder selected
        cases left : PaperCordis.StageRecovery.tableAt raw holder selected <;>
          cases right : PaperCordis.StageRecovery.tableAt typed holder selected <;>
          simp only [left, right, PaperCordis.Iterators.OptionRel, Option.map_none, Option.map_some] at atKey ⊢ <;>
          try trivial
        obtain ⟨value, decoded, rfl⟩ := atKey
        obtain ⟨restored, called, interpreted⟩ := agrees _ _ decoded
        exact ⟨restored, interpreted, by simp [called]⟩
      · simpa only [if_neg acts] using aligned owner key

/-- Agreement on name presence at every preceding cut forces the same
birth stamp, independently of the value and inverse representations. -/
theorem guarded_birth_stamps_agree
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D} {rawLength typedLength : Nat}
    (raw : GuardedHistory.Trace rawProgram rawLength)
    (typed : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram typedProgram) typedLength)
    (cut : Nat) (rawBound : cut ≤ rawLength) (typedBound : cut ≤ typedLength)
    (presence : ∀ i, i ≤ cut → ∀ name, raw.state i name = none ↔ typed.state i name = none) :
    (raw.notes cut).1 = (typed.notes cut).1 := by
  rw [raw.notes_eq cut rawBound, typed.notes_eq cut typedBound]
  funext name
  change Incarnation.birthAt raw.state name cut = Incarnation.birthAt typed.state name cut
  induction cut with
  | zero => simp [Incarnation.birthAt, raw.start, typed.start]
  | succ cut previous =>
    have prior := previous (by omega) (by omega) (fun i earlier => presence i (by omega))
    have occupied := presence (cut + 1) (Nat.le_refl _) name
    cases left : raw.state (cut + 1) name <;> cases right : typed.state (cut + 1) name <;>
      simp_all [Incarnation.birthAt]

/-- Related guarded replay words produce equal retirement fields at every
name when their live birth stamps agree. In particular, both words skip
a retirement whose recorded child name belongs to a later incarnation. -/
theorem guarded_replay_preserves_typed_retirements
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {interpret : ∀ key, D → Option (V key)}
    (live : A → Option Nat)
    {rawWord : List BirthCapture}
    {typedWord : List (IncarnationReplay.Capture A A (PaperCordis.TypedRegistry.Scalar ops))}
    (words : PaperCordis.ObservationLifting.ListRelated (InterpretedCapture interpret) rawWord typedWord)
    (raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D)
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (name : A)
    (initial : (raw name).map PaperCordis.Calculus.Fiber.retired =
      (typed name).map PaperCordis.Calculus.Fiber.retired) :
    (IncarnationReplay.replay live rawWord raw name).map PaperCordis.Calculus.Fiber.retired =
      (IncarnationReplay.replay live typedWord typed name).map PaperCordis.Calculus.Fiber.retired := by
  have fires : rawWord.any (IncarnationReplay.Capture.retires live name) =
      typedWord.any (IncarnationReplay.Capture.retires live name) := by
    induction words with
    | nil => rfl
    | @cons rawHead typedHead _ _ head _ tail =>
      have each : IncarnationReplay.Capture.retires live name rawHead =
          IncarnationReplay.Capture.retires live name typedHead := by
        cases head <;> rfl
      simp only [List.any_cons, each, tail]
  rw [IncarnationReplay.replay_retired, IncarnationReplay.replay_retired, fires]
  simpa only [Option.map_map, Function.comp_def] using
    congrArg (Option.map (fun flag => flag || typedWord.any (IncarnationReplay.Capture.retires live name))) initial

omit [DecidableEq α] in
/-- Compare phases by their rule-relevant control fields. The saved
inverse words have their own stamped interpretation. -/
def phaseControl {Undo : Type} :
    PaperCordis.Calculus.Phase A A D Undo → PaperCordis.Calculus.Phase A A D Unit
  | .inactive => .inactive
  | .reloading code _ view => .reloading code [] view
  | .active _ view => .active [] view
  | .unloading _ view => .unloading [] view

omit [DecidableEq α] in
/-- The raw and typed registries agree on occupied names, control fields,
and key-dependent interpretations of their bindings. -/
def InterpretedRegistry
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    (interpret : ∀ key, D → Option (V key))
    (raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D)
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D) : Prop :=
  ∀ name, PaperCordis.Iterators.OptionRel (fun first second =>
    first.component = second.component ∧ first.parent = second.parent ∧ first.retired = second.retired ∧
    phaseControl first.phase = phaseControl second.phase ∧
    ∀ key, PaperCordis.Iterators.OptionRel
      (fun datum scalar => ∃ value, interpret key datum = some value ∧
        scalar = PaperCordis.TypedCoeffectReplay.pack key value)
      (first.table key) (second.table key)) (raw name) (typed name)

omit [DecidableEq α] in
/-- Interpreting values and inverse tokens preserves installed views. -/
theorem interpreted_registry_view
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {interpret : ∀ key, D → Option (V key)} {raw} {typed : PaperCordis.TypedRegistry.RawRegistry A ops D}
    (related : InterpretedRegistry interpret raw typed) (name : A) :
    PaperCordis.ControlFrame.viewAt raw name = PaperCordis.ControlFrame.viewAt typed name := by
  have row := related name
  cases first : raw name <;> cases second : typed name <;>
    simp [first, second, PaperCordis.Iterators.OptionRel, PaperCordis.ControlFrame.viewAt] at row ⊢
  have preserves {Undo : Type} (phase : PaperCordis.Calculus.Phase A A D Undo) :
      (phaseControl phase).committed = phase.committed := by cases phase <;> rfl
  simpa only [preserves] using congrArg PaperCordis.Calculus.Phase.committed row.2.2.2.1

/-- Applying the same command preserves the full registry correspondence.
Insertion installs matching empty rows and removal erases the same name. -/
theorem interpreted_registry_command
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {interpret : ∀ key, D → Option (V key)}
    {raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    {typed : PaperCordis.TypedRegistry.RawRegistry A ops D}
    (related : InterpretedRegistry interpret raw typed)
    (command : PaperCordis.OrchestrationSorting.Command A A D) :
    InterpretedRegistry interpret (command.apply raw) (command.apply typed) := by
  intro name
  have before := related name
  cases command with
  | insert actor component =>
    by_cases selected : name = actor
    · simp [PaperCordis.OrchestrationSorting.Command.apply, PaperCordis.Calculus.put, selected,
        PaperCordis.Calculus.fresh, PaperCordis.Iterators.OptionRel, phaseControl]
    · simpa [PaperCordis.OrchestrationSorting.Command.apply, PaperCordis.Calculus.put, selected] using before
  | retire actor =>
    by_cases selected : name = actor
    · cases first : raw name <;> cases second : typed name <;>
        simp_all [PaperCordis.OrchestrationSorting.Command.apply, PaperCordis.Calculus.retire,
          PaperCordis.Calculus.modify, PaperCordis.Iterators.OptionRel]
    · simpa [PaperCordis.OrchestrationSorting.Command.apply, PaperCordis.Calculus.retire,
        PaperCordis.Calculus.modify, selected] using before
  | remove actor =>
    by_cases selected : name = actor
    · simp [PaperCordis.OrchestrationSorting.Command.apply, PaperCordis.Calculus.erase, selected,
        PaperCordis.Iterators.OptionRel]
    · simpa [PaperCordis.OrchestrationSorting.Command.apply, PaperCordis.Calculus.erase, selected] using before

/-- Matching phase edits preserve registry correspondence. -/
theorem interpreted_registry_mark
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {interpret : ∀ key, D → Option (V key)}
    {raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    {typed : PaperCordis.TypedRegistry.RawRegistry A ops D}
    (related : InterpretedRegistry interpret raw typed)
    (actor : A) {rawPhase typedPhase}
    (control : phaseControl rawPhase = phaseControl typedPhase) :
    InterpretedRegistry interpret (PaperCordis.Calculus.mark raw actor rawPhase)
      (PaperCordis.Calculus.mark typed actor typedPhase) := by
  intro name
  have before := related name
  by_cases selected : name = actor
  · cases first : raw name <;> cases second : typed name <;>
      simp_all [PaperCordis.Calculus.mark, PaperCordis.Calculus.modify, PaperCordis.Iterators.OptionRel]
  · simpa [PaperCordis.Calculus.mark, PaperCordis.Calculus.modify, selected] using before

/-- Writing corresponding bindings preserves the registry interpretation. -/
theorem interpreted_registry_write
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {interpret : ∀ key, D → Option (V key)}
    {raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    {typed : PaperCordis.TypedRegistry.RawRegistry A ops D}
    (related : InterpretedRegistry interpret raw typed)
    (owner key : A) (datum : Option D) (scalar : Option (PaperCordis.TypedRegistry.Scalar ops))
    (binding : PaperCordis.Iterators.OptionRel
      (fun value result => ∃ decoded, interpret key value = some decoded ∧
        result = PaperCordis.TypedCoeffectReplay.pack key decoded) datum scalar) :
    InterpretedRegistry interpret (PaperCordis.Stages.write raw owner key datum)
      (PaperCordis.Stages.write typed owner key scalar) := by
  intro name
  have before := related name
  by_cases selected : name = owner
  · subst name
    cases first : raw owner <;> cases second : typed owner <;>
      simp [PaperCordis.Stages.write, PaperCordis.Calculus.modify, first, second,
        PaperCordis.Iterators.OptionRel] at before ⊢
    obtain ⟨component, parent, retired, phase, tables⟩ := before
    refine ⟨component, parent, retired, phase, ?_⟩
    intro selected
    by_cases atKey : selected = key
    · subst selected
      simpa [PaperCordis.Iterators.OptionRel] using binding
    · simpa only [if_neg atKey] using tables selected
  · simpa [PaperCordis.Stages.write, PaperCordis.Calculus.modify, selected] using before

omit [DecidableEq α] in
/-- Lookup of a typed binding preserves its key and interpretation. -/
theorem interpreted_registry_tables
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {interpret : ∀ key, D → Option (V key)}
    {raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    {typed : PaperCordis.TypedRegistry.RawRegistry A ops D}
    (related : InterpretedRegistry interpret raw typed) (owner key : A) :
    PaperCordis.Iterators.OptionRel
      (fun datum scalar => ∃ value, interpret key datum = some value ∧
        scalar = PaperCordis.TypedCoeffectReplay.pack key value)
      (PaperCordis.StageRecovery.tableAt raw owner key)
      (PaperCordis.StageRecovery.tableAt typed owner key) := by
  have prior := related owner
  cases left : raw owner <;> cases right : typed owner <;>
    simp [PaperCordis.StageRecovery.tableAt, left, right, PaperCordis.Iterators.OptionRel] at prior ⊢
  exact prior.2.2.2.2 key

/-- Guarded replay preserves all interpreted registry fields when the
capture words match and both sides use the same live birth stamps. -/
theorem interpreted_registry_replay
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {interpret : ∀ key, D → Option (V key)}
    {raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    {typed : PaperCordis.TypedRegistry.RawRegistry A ops D}
    (related : InterpretedRegistry interpret raw typed)
    (live : A → Option Nat)
    {rawWord : List BirthCapture}
    {typedWord : List (IncarnationReplay.Capture A A (PaperCordis.TypedRegistry.Scalar ops))}
    (words : PaperCordis.ObservationLifting.ListRelated (InterpretedCapture interpret) rawWord typedWord) :
    InterpretedRegistry interpret (IncarnationReplay.replay live rawWord raw)
      (IncarnationReplay.replay live typedWord typed) := by
  have tables owner key := guarded_replay_preserves_typed_tables interpret live live words raw typed
    (by
      intro name key
      have prior := related name
      cases left : raw name <;> cases right : typed name <;>
        simp [PaperCordis.StageRecovery.tableAt, left, right, PaperCordis.Iterators.OptionRel] at prior ⊢
      exact prior.2.2.2.2 key) owner key
  intro name
  have before := related name
  cases rawBefore : raw name with
  | none =>
    have typedBefore : typed name = none := by
      cases found : typed name <;> simp_all [PaperCordis.Iterators.OptionRel]
    rw [(IncarnationReplay.replay_presence live rawWord raw name).mpr rawBefore,
      (IncarnationReplay.replay_presence live typedWord typed name).mpr typedBefore]
    trivial
  | some rawRow =>
    cases typedBefore : typed name with
    | none => simp [rawBefore, typedBefore, PaperCordis.Iterators.OptionRel] at before
    | some typedRow =>
      obtain ⟨a, rawAfter, rawComponent, rawParent, rawPhase⟩ :=
        IncarnationReplay.replay_keeps_control live rawWord raw name rawRow rawBefore
      obtain ⟨b, typedAfter, typedComponent, typedParent, typedPhase⟩ :=
        IncarnationReplay.replay_keeps_control live typedWord typed name typedRow typedBefore
      simp only [rawBefore, typedBefore, PaperCordis.Iterators.OptionRel] at before
      have flags := guarded_replay_preserves_typed_retirements live words raw typed name
        (by rw [rawBefore, typedBefore]; exact congrArg some before.2.2.1)
      rw [rawAfter, typedAfter] at flags ⊢
      refine ⟨rawComponent.trans (before.1.trans typedComponent.symm),
        rawParent.trans (before.2.1.trans typedParent.symm), Option.some.inj flags,
        by rw [rawPhase, typedPhase]; exact before.2.2.2.1, ?_⟩
      intro key
      simpa only [PaperCordis.StageRecovery.tableAt, rawAfter, typedAfter, Option.bind_some] using tables name key

omit [DecidableEq α] in
/-- Reliance depends on component requirements and installed views.
Those fields can be compared across different scalar and inverse types. -/
theorem interpreted_relied_iff
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    (raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D)
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (components : ∀ name, (raw name).map PaperCordis.Calculus.Fiber.component =
      (typed name).map PaperCordis.Calculus.Fiber.component)
    (views : ∀ name, PaperCordis.ControlFrame.viewAt raw name = PaperCordis.ControlFrame.viewAt typed name)
    (actor : A) : PaperCordis.Calculus.Relied raw actor ↔ PaperCordis.Calculus.Relied typed actor := by
  unfold PaperCordis.Calculus.Relied
  apply exists_congr
  intro name
  apply and_congr_right
  intro _
  have component := components name
  have view := views name
  cases first : raw name <;> cases second : typed name <;>
    simp only [PaperCordis.ControlFrame.viewAt, first, second, Option.map_none, Option.map_some,
      Option.bind_none, Option.bind_some, Option.some.injEq, reduceCtorEq] at component view ⊢
  rw [component, view]

omit [DecidableEq α] in
/-- Target tests agree when the registries agree on declarations, retirement,
provider availability, and binding presence. No scalar equality is needed. -/
theorem interpreted_target_iff
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    (raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D)
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (components : ∀ name, (raw name).map PaperCordis.Calculus.Fiber.component =
      (typed name).map PaperCordis.Calculus.Fiber.component)
    (retired : ∀ name, (raw name).map PaperCordis.Calculus.Fiber.retired =
      (typed name).map PaperCordis.Calculus.Fiber.retired)
    (available : ∀ name,
      ((raw name).map fun row => row.phase.available).getD False ↔
      ((typed name).map fun row => row.phase.available).getD False)
    (bindings : ∀ owner key, PaperCordis.StageRecovery.tableAt raw owner key = none ↔
      PaperCordis.StageRecovery.tableAt typed owner key = none)
    (actor : A) (view : PaperCordis.Calculus.View A A) :
    PaperCordis.Calculus.Target raw actor view ↔ PaperCordis.Calculus.Target typed actor view := by
  have component := components actor
  have flag := retired actor
  unfold PaperCordis.Calculus.Target
  cases first : raw actor <;> cases second : typed actor <;>
    simp only [first, second, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at component flag ⊢
  rw [component, flag]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro key
  apply imp_congr_right
  intro _
  have provider := components (view key)
  have phase := available (view key)
  have value := bindings (view key) key
  cases left : raw (view key) <;> cases right : typed (view key) <;>
    simp only [PaperCordis.StageRecovery.tableAt, left, right, Option.map_some, Option.map_none,
      Option.bind_some, Option.bind_none, Option.getD_some, Option.getD_none, reduceCtorEq] at provider phase value ⊢
  exact and_congr phase (not_congr value)

/-- Interpret an actual guarded unload on a typed cut. The installed
views and component declarations transfer its reliance guard. The
interpreted capture word transfers table values and retirement flags. -/
theorem guarded_unload_interpreted
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    (interpret : ∀ key, D → Option (V key)) (actor : A)
    {raw after : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    {notes : Vestigial.CutNotes A A D}
    (unloaded : GuardedSuffix.Unload actor raw notes after)
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (typedNotes : Vestigial.CutNotes A A (PaperCordis.TypedRegistry.Scalar ops))
    (live : typedNotes.1 = notes.1)
    (words : PaperCordis.ObservationLifting.ListRelated (InterpretedCapture interpret)
      (notes.2 actor) (typedNotes.2 actor))
    (components : ∀ name, (raw name).map PaperCordis.Calculus.Fiber.component =
      (typed name).map PaperCordis.Calculus.Fiber.component)
    (views : ∀ name, PaperCordis.ControlFrame.viewAt raw name = PaperCordis.ControlFrame.viewAt typed name)
    (phase : ∃ row view, typed actor = some row ∧
      row.phase = .unloading ((typedNotes.2 actor).map IncarnationReplay.Capture.token) view)
    (retired : ∀ name, (raw name).map PaperCordis.Calculus.Fiber.retired =
      (typed name).map PaperCordis.Calculus.Fiber.retired)
    (tables : ∀ owner key, PaperCordis.Iterators.OptionRel
      (fun datum scalar => ∃ value, interpret key datum = some value ∧
        scalar = PaperCordis.TypedCoeffectReplay.pack key value)
      (PaperCordis.StageRecovery.tableAt raw owner key)
      (PaperCordis.StageRecovery.tableAt typed owner key)) :
    ∃ output, GuardedSuffix.Unload actor typed typedNotes output ∧
      (∀ name, PaperCordis.ControlFrame.viewAt after name =
        PaperCordis.ControlFrame.viewAt output name) ∧
      (∀ name, (after name).map PaperCordis.Calculus.Fiber.retired =
        (output name).map PaperCordis.Calculus.Fiber.retired) ∧
      ∀ owner key, PaperCordis.Iterators.OptionRel
        (fun datum scalar => ∃ value, interpret key datum = some value ∧
          scalar = PaperCordis.TypedCoeffectReplay.pack key value)
        (PaperCordis.StageRecovery.tableAt after owner key)
        (PaperCordis.StageRecovery.tableAt output owner key) := by
  have rawViews := GuardedHistory.unload_views unloaded
  obtain ⟨_, _, _, _, free, rfl⟩ := unloaded
  obtain ⟨row, view, present, unloading⟩ := phase
  let output := PaperCordis.Calculus.mark
    (IncarnationReplay.replay typedNotes.1 (typedNotes.2 actor) typed) actor .inactive
  have step : GuardedSuffix.Unload actor typed typedNotes output :=
    ⟨row, view, present, unloading,
      fun relied => free ((interpreted_relied_iff raw typed components views actor).mpr relied), rfl⟩
  refine ⟨output, step, ?_, ?_, ?_⟩
  · intro name
    rw [rawViews, GuardedHistory.unload_views step, views name]
  · intro name
    have flags := guarded_replay_preserves_typed_retirements notes.1 words raw typed name (retired name)
    unfold output
    rw [live]
    unfold PaperCordis.Calculus.mark PaperCordis.Calculus.modify
    by_cases selected : name = actor
    · simp only [if_pos selected, Option.map_map, Function.comp_def]
      exact flags
    · simpa only [if_neg selected] using flags
  · intro owner key
    unfold output
    rw [PaperCordis.StageRecovery.tableAt_mark, PaperCordis.StageRecovery.tableAt_mark]
    exact guarded_replay_preserves_typed_tables interpret notes.1 typedNotes.1 words raw typed tables owner key

omit [DecidableEq α] in
/-- Matching declarations and installed views transfer dependency routing
before looking up the key's value. -/
theorem interpreted_binding_owner
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    (raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D)
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (actor key : A)
    (component : (raw actor).map PaperCordis.Calculus.Fiber.component =
      (typed actor).map PaperCordis.Calculus.Fiber.component)
    (view : PaperCordis.ControlFrame.viewAt raw actor = PaperCordis.ControlFrame.viewAt typed actor) :
    PaperCordis.Stages.bindingOwner raw actor key = PaperCordis.Stages.bindingOwner typed actor key := by
  unfold PaperCordis.Stages.bindingOwner
  cases first : raw actor <;> cases second : typed actor <;>
    simp only [PaperCordis.ControlFrame.viewAt, first, second, Option.map_none, Option.map_some,
      Option.bind_none, Option.bind_some, Option.some.injEq, reduceCtorEq] at component view
  · rfl
  · simp [Bind.bind, component, view]

/-- Interpret a reached dependency-operation landing, preserving its
binding owner, selected continuation, and captured partial inverse.
The operation interpretation supplies the typed call and its outcome at
the actual input value and relates the captured inverse on its domain. -/
theorem interpreted_operation_landing
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D}
    (interpret : ∀ key, D → Option (V key))
    (raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D)
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (actor owner key : A) (code : D) (stamp : Nat)
    (input output outcome : D) (undo : D → D)
    (call : D → Except D (D × (D → D) × D))
    (rawAction : (rawProgram code).action = .operate key call)
    (located : PaperCordis.Stages.location raw actor key = some (owner, input))
    (executed : call input = .ok (output, undo, outcome))
    (component : (raw actor).map PaperCordis.Calculus.Fiber.component =
      (typed actor).map PaperCordis.Calculus.Fiber.component)
    (view : PaperCordis.ControlFrame.viewAt raw actor = PaperCordis.ControlFrame.viewAt typed actor)
    (related : InterpretedRegistry interpret raw typed)
    (interprets : ∀ value, interpret key input = some value →
      ∃ (name : ops.Name key) (argument : ops.Argument key name) (changed : V key)
        (restore : V key → Option (V key)) (returned : ops.Outcome key name),
        (typedProgram code).action = .operate key name argument ∧
        (ops.operation key name argument).run value = some (changed, restore, returned) ∧
        interpret key output = some changed ∧
        (typedProgram code).next (.operation key name returned) = (rawProgram code).next (.value outcome) ∧
        ∀ datum interpreted, interpret key datum = some interpreted →
          ∃ restored, restore interpreted = some restored ∧ interpret key (undo datum) = some restored) :
    PaperCordis.Stages.Land rawProgram actor code raw (PaperCordis.Stages.write raw owner key (some output))
      (.operate owner key undo) ((rawProgram code).next (.value outcome)) ∧
    ∃ after inverse,
      PaperCordis.Stages.Land (PaperCordis.TypedRegistry.encodeProgram typedProgram) actor code typed after
        inverse ((rawProgram code).next (.value outcome)) ∧
      InterpretedCapture interpret ⟨.operate owner key undo, stamp⟩ ⟨inverse, stamp⟩ ∧
      InterpretedRegistry interpret (PaperCordis.Stages.write raw owner key (some output)) after := by
  have tables holder selected := interpreted_registry_tables related holder selected
  refine ⟨.operate raw actor code key call owner input output undo outcome rawAction located executed, ?_⟩
  have rawBinding := PaperCordis.PartialReplayRegistry.located_value located
  have inputRelated := tables owner key
  rw [rawBinding] at inputRelated
  cases typedBinding : PaperCordis.StageRecovery.tableAt typed owner key with
  | none => simp [typedBinding, PaperCordis.Iterators.OptionRel] at inputRelated
  | some scalar =>
    rw [typedBinding] at inputRelated
    obtain ⟨value, decoded, rfl⟩ := inputRelated
    obtain ⟨name, argument, changed, restore, returned, action, called, produced, next, inverse⟩ :=
      interprets value decoded
    have route : PaperCordis.Stages.bindingOwner typed actor key = some owner :=
      (interpreted_binding_owner raw typed actor key component view).symm.trans
        (PaperCordis.Stages.location_owner located)
    have typedLocated : PaperCordis.Stages.location typed actor key =
        some (owner, PaperCordis.TypedCoeffectReplay.pack key value) := by
      simpa [PaperCordis.Stages.location, route, PaperCordis.StageRecovery.tableAt] using
        congrArg (Option.map (fun binding => (owner, binding))) typedBinding
    have selected : ((PaperCordis.TypedRegistry.encodeProgram typedProgram) code).action =
        .operate key (PaperCordis.TypedRegistry.encodeOperation ops key name argument) := by
      simp [PaperCordis.TypedRegistry.encodeProgram, PaperCordis.TypedRegistry.encodeInstruction,
        action, PaperCordis.TypedRegistry.encodeAction]
    have ran : PaperCordis.TypedRegistry.encodeOperation ops key name argument
        (PaperCordis.TypedCoeffectReplay.pack key value) =
        .ok (PaperCordis.TypedCoeffectReplay.pack key changed, PaperCordis.TypedCoeffectReplay.encodeMap key restore,
          PaperCordis.TypedRegistry.packOutcome ops key name returned) := by
      simp [PaperCordis.TypedRegistry.encodeOperation, called]
    have landed := PaperCordis.Stages.Performed.toLand (PaperCordis.TypedRegistry.encodeProgram typedProgram)
      (.operate typed actor code key _ owner _ _ _ _ selected typedLocated ran)
    have continuation : (PaperCordis.TypedRegistry.encodeProgram typedProgram code).next
        (.value (PaperCordis.TypedRegistry.packOutcome ops key name returned)) =
        (rawProgram code).next (.value outcome) := by
      simpa only [PaperCordis.TypedRegistry.encodeOutcome, PaperCordis.TypedRegistry.encodeInstruction_next] using
        (PaperCordis.TypedRegistry.encodeInstruction_next (typedProgram code) (.operation key name returned)).trans next
    rw [continuation] at landed
    exact ⟨_, _, landed, .operate owner key stamp undo restore inverse,
      interpreted_registry_write related owner key (some output)
        (some (PaperCordis.TypedCoeffectReplay.pack key changed)) ⟨changed, produced, rfl⟩⟩

/-- Interpret a Unit landing with its selected continuation and capture. -/
theorem interpreted_unit_landing
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D}
    (interpret : ∀ key, D → Option (V key))
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (actor : A) (code : D) (stamp : Nat)
    (typedAction : (typedProgram code).action = .unit)
    (next : (typedProgram code).next .unit = (rawProgram code).next .unit) :
    PaperCordis.Stages.Land (PaperCordis.TypedRegistry.encodeProgram typedProgram) actor code typed
      typed .unit ((rawProgram code).next .unit) ∧
    InterpretedCapture (ops := ops) interpret ⟨.unit, stamp⟩ ⟨.unit, stamp⟩ := by
  have action : ((PaperCordis.TypedRegistry.encodeProgram typedProgram) code).action = .unit := by
    simp [PaperCordis.TypedRegistry.encodeProgram, PaperCordis.TypedRegistry.encodeInstruction,
      PaperCordis.TypedRegistry.encodeAction, typedAction]
  have continuation : ((PaperCordis.TypedRegistry.encodeProgram typedProgram) code).next .unit =
      (rawProgram code).next .unit :=
    (PaperCordis.TypedRegistry.encodeInstruction_next (typedProgram code) .unit).trans next
  exact ⟨continuation ▸ .unit typed actor code action, .unit stamp⟩

/-- Interpret a provision at the same vacant binding, retaining the
continuation selected by the provided value. -/
theorem interpreted_provision_landing
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D}
    (interpret : ∀ key, D → Option (V key))
    (raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D)
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (actor key : A) (code : D) (stamp : Nat) (datum : D) (value : V key)
    (typedAction : (typedProgram code).action = .provide key value)
    (decoded : interpret key datum = some value)
    (next : (typedProgram code).next (.provision key value) = (rawProgram code).next (.value datum))
    (components : (raw actor).map PaperCordis.Calculus.Fiber.component =
      (typed actor).map PaperCordis.Calculus.Fiber.component)
    (available : ∃ row, raw actor = some row ∧ row.component.provides key = true ∧ row.table key = none)
    (related : InterpretedRegistry interpret raw typed) :
    ∃ after,
      PaperCordis.Stages.Land (PaperCordis.TypedRegistry.encodeProgram typedProgram) actor code typed
        after (.restrict actor key) ((rawProgram code).next (.value datum)) ∧
      InterpretedCapture (ops := ops) interpret ⟨.restrict actor key, stamp⟩ ⟨.restrict actor key, stamp⟩ ∧
      InterpretedRegistry interpret (PaperCordis.Stages.write raw actor key (some datum)) after := by
  have tables holder selected := interpreted_registry_tables related holder selected
  obtain ⟨row, present, declared, vacant⟩ := available
  obtain ⟨typedRow, typedPresent, same⟩ := Option.map_eq_some_iff.mp
    (by simpa only [present, Option.map_some] using components.symm)
  have typedVacant : typedRow.table key = none := by
    have bound := tables actor key
    cases table : typedRow.table key <;>
      simp [PaperCordis.StageRecovery.tableAt, present, typedPresent, vacant, table,
        PaperCordis.Iterators.OptionRel] at bound ⊢
  have action : ((PaperCordis.TypedRegistry.encodeProgram typedProgram) code).action =
      .provide key (PaperCordis.TypedCoeffectReplay.pack key value) := by
    simp [PaperCordis.TypedRegistry.encodeProgram, PaperCordis.TypedRegistry.encodeInstruction,
      PaperCordis.TypedRegistry.encodeAction, typedAction]
  have continuation : ((PaperCordis.TypedRegistry.encodeProgram typedProgram) code).next
        (.value (PaperCordis.TypedCoeffectReplay.pack key value)) = (rawProgram code).next (.value datum) :=
    (PaperCordis.TypedRegistry.encodeInstruction_next (typedProgram code) (.provision key value)).trans next
  have landed := PaperCordis.Stages.Performed.toLand (PaperCordis.TypedRegistry.encodeProgram typedProgram)
    (.provide typed actor code typedRow key _ action typedPresent (same.symm ▸ declared) typedVacant)
  rw [continuation] at landed
  exact ⟨_, landed, .restrict actor key stamp,
    interpreted_registry_write related actor key (some datum)
      (some (PaperCordis.TypedCoeffectReplay.pack key value)) ⟨value, decoded, rfl⟩⟩

/-- Interpret an allocation at its actual draw. Matching declarations
transfer freshness and provision reservations to the typed registry.
Both landings install the same child component and capture its name. -/
theorem interpreted_allocation_landing
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D}
    (interpret : ∀ key, D → Option (V key))
    (raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D)
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (actor child : A) (code : D) (stamp : Nat) (component : PaperCordis.Calculus.Component A D)
    (rawAction : (rawProgram code).action = .instantiate component)
    (typedAction : (typedProgram code).action = .instantiate component)
    (next : (typedProgram code).next (.child child) = (rawProgram code).next (.child child))
    (ready : PaperCordis.Calculus.Insertable raw child component (some actor))
    (declarations : ∀ name, (raw name).map PaperCordis.Calculus.Fiber.component =
      (typed name).map PaperCordis.Calculus.Fiber.component) :
    PaperCordis.Stages.Land rawProgram actor code raw
      (PaperCordis.Calculus.put raw child (PaperCordis.Calculus.fresh component (some actor)))
      (.retire child) ((rawProgram code).next (.child child)) ∧
    PaperCordis.Stages.Land (PaperCordis.TypedRegistry.encodeProgram typedProgram) actor code typed
      (PaperCordis.Calculus.put typed child (PaperCordis.Calculus.fresh component (some actor)))
      (.retire child) ((rawProgram code).next (.child child)) ∧
    InterpretedCapture (ops := ops) interpret ⟨.retire child, stamp⟩ ⟨.retire child, stamp⟩ ∧
    PaperCordis.RuleEvaluation.TablesUnchanged raw
      (PaperCordis.Calculus.put raw child (PaperCordis.Calculus.fresh component (some actor))) ∧
    PaperCordis.RuleEvaluation.TablesUnchanged typed
      (PaperCordis.Calculus.put typed child (PaperCordis.Calculus.fresh component (some actor))) := by
  have absent (name : A) : raw name = none ↔ typed name = none := by
    have same := declarations name
    cases h : raw name <;> cases j : typed name <;> simp_all
  have typedReady : PaperCordis.Calculus.Insertable typed child component (some actor) := by
    refine ⟨(absent child).mp ready.1, ?_, ?_⟩
    · intro parent named gone
      exact ready.2.1 parent named ((absent parent).mpr gone)
    · intro other key
      have reserved := ready.2.2 other key
      have same := declarations other
      cases h : raw other <;> cases j : typed other <;>
        simp_all
  have selected : ((PaperCordis.TypedRegistry.encodeProgram typedProgram) code).action =
      .instantiate component := by
    simp [PaperCordis.TypedRegistry.encodeProgram, PaperCordis.TypedRegistry.encodeInstruction,
      PaperCordis.TypedRegistry.encodeAction, typedAction]
  have continuation : ((PaperCordis.TypedRegistry.encodeProgram typedProgram) code).next (.child child) =
      (rawProgram code).next (.child child) :=
    (PaperCordis.TypedRegistry.encodeInstruction_next (typedProgram code) (.child child)).trans next
  exact ⟨.instantiate raw actor code component child rawAction ready,
    continuation ▸ .instantiate typed actor code component child selected typedReady, .retire child stamp,
    (PaperCordis.RuleEvaluation.Edit.insert child component (some actor)).preserves_tables raw ready.1,
    (PaperCordis.RuleEvaluation.Edit.insert child component (some actor)).preserves_tables typed typedReady.1⟩

/-- Interpret the actions and outcomes of the raw program. Operation
agreement is required for successful calls at interpreted inputs, and
the saved inverse must agree on values represented at its key. -/
structure ProgramInterpretation
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    (interpret : ∀ key, D → Option (V key))
    (raw : LivePaperProgram) (typed : D → PaperCordis.TypedRegistry.Instruction A ops D) : Prop where
  unit : ∀ code, (raw code).action = .unit →
    (typed code).action = .unit ∧ (typed code).next .unit = (raw code).next .unit
  provision : ∀ code key datum, (raw code).action = .provide key datum →
    ∃ value, interpret key datum = some value ∧ (typed code).action = .provide key value ∧
      (typed code).next (.provision key value) = (raw code).next (.value datum)
  allocation : ∀ code component child, (raw code).action = .instantiate component →
    (typed code).action = .instantiate component ∧
      (typed code).next (.child child) = (raw code).next (.child child)
  operation : ∀ code key call input output undo outcome, (raw code).action = .operate key call →
    call input = .ok (output, undo, outcome) → ∀ value, interpret key input = some value →
      ∃ (name : ops.Name key) (argument : ops.Argument key name) (changed : V key)
        (restore : V key → Option (V key)) (returned : ops.Outcome key name),
        (typed code).action = .operate key name argument ∧
        (ops.operation key name argument).run value = some (changed, restore, returned) ∧
        interpret key output = some changed ∧
        (typed code).next (.operation key name returned) = (raw code).next (.value outcome) ∧
        ∀ datum interpreted, interpret key datum = some interpreted →
          ∃ restored, restore interpreted = some restored ∧ interpret key (undo datum) = some restored

/-- The primitive interpretation gives the complete landing premise for
the guarded trace construction. -/
theorem interpreted_registry_landing
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {interpret : ∀ key, D → Option (V key)}
    {rawProgram : LivePaperProgram}
    {typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D}
    (program : ProgramInterpretation interpret rawProgram typedProgram)
    {raw middle : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    {typed : PaperCordis.TypedRegistry.RawRegistry A ops D}
    (related : InterpretedRegistry interpret raw typed)
    {actor : A} {code : D} {token : PaperCordis.Stages.Inverse A A D} {next : Option D}
    (stamp : Nat) (land : PaperCordis.Stages.Land rawProgram actor code raw middle token next) :
    ∃ typedMiddle typedToken,
      PaperCordis.Stages.Land (PaperCordis.TypedRegistry.encodeProgram typedProgram)
        actor code typed typedMiddle typedToken next ∧
      InterpretedCapture interpret ⟨token, stamp⟩ ⟨typedToken, stamp⟩ ∧
      InterpretedRegistry interpret middle typedMiddle := by
  have components name : (raw name).map PaperCordis.Calculus.Fiber.component =
      (typed name).map PaperCordis.Calculus.Fiber.component := by
    have prior := related name
    cases left : raw name <;> cases right : typed name <;>
      simp [left, right, PaperCordis.Iterators.OptionRel] at prior ⊢
    exact prior.1
  have view := interpreted_registry_view related actor
  cases land with
  | unit _ _ _ selected =>
    obtain ⟨action, continuation⟩ := program.unit code selected
    obtain ⟨lifted, capture⟩ :=
      interpreted_unit_landing (rawProgram := rawProgram) interpret typed actor code stamp action continuation
    exact ⟨typed, .unit, lifted, capture, related⟩
  | provide _ _ _ row key datum selected present declared vacant =>
    obtain ⟨value, decoded, action, continuation⟩ := program.provision code key datum selected
    obtain ⟨after, lifted, capture, output⟩ :=
      interpreted_provision_landing (rawProgram := rawProgram) interpret raw typed actor key code stamp
        datum value action decoded continuation (components actor) ⟨row, present, declared, vacant⟩ related
    exact ⟨after, _, lifted, capture, output⟩
  | operate _ _ _ key call owner input output undo outcome selected located executed =>
    exact (interpreted_operation_landing interpret raw typed actor owner key code stamp input output outcome undo call
      selected located executed (components actor) view related
      (program.operation code key call input output undo outcome selected executed)).2
  | instantiate _ _ _ component child selected ready =>
    obtain ⟨action, continuation⟩ := program.allocation code component child selected
    obtain ⟨_, lifted, capture, _, _⟩ :=
      interpreted_allocation_landing interpret raw typed actor child code stamp component selected
        action continuation ready components
    refine ⟨_, _, lifted, capture, ?_⟩
    intro name
    by_cases selected : name = child
    · simp [PaperCordis.Calculus.put, selected, PaperCordis.Calculus.fresh,
        PaperCordis.Iterators.OptionRel, phaseControl]
    · simpa [PaperCordis.Calculus.put, selected] using related name

/-- A matched change of the two saved inverse words at one cut. -/
def InterpretedStackUpdate
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    (interpret : ∀ key, D → Option (V key))
    (raw rawAfter : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D)
    (typed typedAfter : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (actor : A) (stamp : Nat) : Prop :=
  (PaperCordis.PartialReplayRegistry.saved rawAfter = PaperCordis.PartialReplayRegistry.saved raw ∧
    PaperCordis.PartialReplayRegistry.saved typedAfter = PaperCordis.PartialReplayRegistry.saved typed) ∨
  ((∀ name, PaperCordis.PartialReplayRegistry.saved rawAfter name =
      if name = actor then [] else PaperCordis.PartialReplayRegistry.saved raw name) ∧
    (∀ name, PaperCordis.PartialReplayRegistry.saved typedAfter name =
      if name = actor then [] else PaperCordis.PartialReplayRegistry.saved typed name)) ∨
  ∃ rawToken typedToken, InterpretedCapture interpret ⟨rawToken, stamp⟩ ⟨typedToken, stamp⟩ ∧
    (∀ name, PaperCordis.PartialReplayRegistry.saved rawAfter name =
      if name = actor then rawToken :: PaperCordis.PartialReplayRegistry.saved raw name
      else PaperCordis.PartialReplayRegistry.saved raw name) ∧
    (∀ name, PaperCordis.PartialReplayRegistry.saved typedAfter name =
      if name = actor then typedToken :: PaperCordis.PartialReplayRegistry.saved typed name
      else PaperCordis.PartialReplayRegistry.saved typed name)

/-- Related capture annotations survive synchronized stack updates. Both
cuts use the same actor and stamp, including when a push is followed by
a Divert or the stack is cleared by a guarded Unload. -/
theorem interpreted_capture_advance
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {interpret : ∀ key, D → Option (V key)}
    (raw rawAfter : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D)
    (typed typedAfter : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (actor : A) (stamp : Nat)
    (rawNotes : Vestigial.CutNotes A A D)
    (typedNotes : Vestigial.CutNotes A A (PaperCordis.TypedRegistry.Scalar ops))
    (rawProjects : GuardedSuffix.SavedWordsAgree raw rawNotes)
    (typedProjects : GuardedSuffix.SavedWordsAgree typed typedNotes)
    (related : ∀ name, PaperCordis.ObservationLifting.ListRelated (InterpretedCapture interpret)
      (rawNotes.2 name) (typedNotes.2 name))
    (updates : InterpretedStackUpdate interpret raw rawAfter typed typedAfter actor stamp) :
    ∀ name, PaperCordis.ObservationLifting.ListRelated (InterpretedCapture interpret)
      ((Vestigial.noteStep raw rawAfter actor stamp rawNotes).2 name)
      ((Vestigial.noteStep typed typedAfter actor stamp typedNotes).2 name) := by
  intro name
  change PaperCordis.ObservationLifting.ListRelated (InterpretedCapture interpret)
    (IncarnationReplay.advance raw rawAfter actor stamp rawNotes.2 name)
    (IncarnationReplay.advance typed typedAfter actor stamp typedNotes.2 name)
  rcases updates with ⟨rawStable, typedStable⟩ | ⟨rawCleared, typedCleared⟩ |
    ⟨rawToken, typedToken, head, rawPush, typedPush⟩
  · rw [IncarnationReplay.advance_control _ _ _ rawProjects rawStable,
      IncarnationReplay.advance_control _ _ _ typedProjects typedStable]
    exact related name
  · rw [IncarnationReplay.advance_cleanup _ _ _ rawCleared,
      IncarnationReplay.advance_cleanup _ _ _ typedCleared]
    by_cases selected : name = actor
    · simpa only [selected, if_true] using
        (PaperCordis.ObservationLifting.ListRelated.nil :
          PaperCordis.ObservationLifting.ListRelated (InterpretedCapture (ops := ops) interpret) [] [])
    · simpa only [if_neg selected] using related name
  · rw [IncarnationReplay.advance_capture _ _ _ rawToken rawPush,
      IncarnationReplay.advance_capture _ _ _ typedToken typedPush]
    by_cases selected : name = actor
    · simpa only [if_pos selected] using
        PaperCordis.ObservationLifting.ListRelated.cons head (related name)
    · simpa only [if_neg selected] using related name

/-- A paired landing and its phase edits supply the synchronized push.
This covers Iter, Finish, and the landing branch of Divert. -/
theorem interpreted_landing_stack_update
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {interpret : ∀ key, D → Option (V key)}
    {rawProgram : LivePaperProgram}
    {typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D}
    {raw middle : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    {typed typedMiddle : PaperCordis.TypedRegistry.RawRegistry A ops D}
    {actor : A} {code : D} {next : Option D} (stamp : Nat)
    {rawToken : PaperCordis.Stages.Inverse A A D}
    {typedToken : PaperCordis.Stages.Inverse A A (PaperCordis.TypedRegistry.Scalar ops)}
    (rawLand : PaperCordis.Stages.Land rawProgram actor code raw middle rawToken next)
    (typedLand : PaperCordis.Stages.Land (PaperCordis.TypedRegistry.encodeProgram typedProgram)
      actor code typed typedMiddle typedToken next)
    (capture : InterpretedCapture interpret ⟨rawToken, stamp⟩ ⟨typedToken, stamp⟩)
    {rawRow typedRow} (rawPresent : raw actor = some rawRow) (typedPresent : typed actor = some typedRow)
    (rawPhase : PaperCordis.Calculus.Phase A A D (PaperCordis.Stages.Inverse A A D))
    (typedPhase : PaperCordis.Calculus.Phase A A D
      (PaperCordis.Stages.Inverse A A (PaperCordis.TypedRegistry.Scalar ops)))
    (rawWord : rawPhase.accumulator = rawToken :: rawRow.phase.accumulator)
    (typedWord : typedPhase.accumulator = typedToken :: typedRow.phase.accumulator) :
    InterpretedStackUpdate interpret raw (PaperCordis.Calculus.mark middle actor rawPhase)
      typed (PaperCordis.Calculus.mark typedMiddle actor typedPhase) actor stamp :=
  Or.inr (Or.inr ⟨rawToken, typedToken, capture,
    PaperCordis.PartialReplayRegistry.saved_after_landing rawProgram rawLand rawRow rawPresent rawPhase rawWord,
    PaperCordis.PartialReplayRegistry.saved_after_landing (PaperCordis.TypedRegistry.encodeProgram typedProgram)
      typedLand typedRow typedPresent typedPhase typedWord⟩)

/-- Phase edits with unchanged accumulators preserve both saved words. -/
theorem interpreted_control_stack_update
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    (interpret : ∀ key, D → Option (V key))
    {raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    {typed : PaperCordis.TypedRegistry.RawRegistry A ops D}
    {actor : A} (stamp : Nat)
    {rawRow typedRow} (rawPresent : raw actor = some rawRow) (typedPresent : typed actor = some typedRow)
    (rawPhase : PaperCordis.Calculus.Phase A A D (PaperCordis.Stages.Inverse A A D))
    (typedPhase : PaperCordis.Calculus.Phase A A D
      (PaperCordis.Stages.Inverse A A (PaperCordis.TypedRegistry.Scalar ops)))
    (rawWord : rawPhase.accumulator = rawRow.phase.accumulator)
    (typedWord : typedPhase.accumulator = typedRow.phase.accumulator) :
    InterpretedStackUpdate interpret raw (PaperCordis.Calculus.mark raw actor rawPhase)
      typed (PaperCordis.Calculus.mark typed actor typedPhase) actor stamp := by
  refine Or.inl ⟨?_, ?_⟩ <;> funext name
  · rw [PaperCordis.PartialReplayRegistry.saved_mark _ _ _ rawPresent, rawWord]
    by_cases selected : name = actor
    · subst name
      simp [PaperCordis.PartialReplayRegistry.saved, rawPresent]
    · simp [selected]
  · rw [PaperCordis.PartialReplayRegistry.saved_mark _ _ _ typedPresent, typedWord]
    by_cases selected : name = actor
    · subst name
      simp [PaperCordis.PartialReplayRegistry.saved, typedPresent]
    · simp [selected]

/-- Interpret an actual Leave. The corresponding typed active phase
supplies its saved word, and target equivalence transfers the stale guard. -/
theorem interpreted_leave_step
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    (typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D)
    (interpret : ∀ key, D → Option (V key))
    {raw rawAfter : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (actor : A) (stamp : Nat)
    (step : PaperCordis.Labeled.Step rawProgram .leave actor raw rawAfter)
    (target : ∀ view, PaperCordis.Calculus.Target raw actor view ↔
      PaperCordis.Calculus.Target typed actor view)
    (active : ∀ row word view, raw actor = some row → row.phase = .active word view →
      ∃ typedRow typedWord, typed actor = some typedRow ∧ typedRow.phase = .active typedWord view) :
    ∃ typedAfter,
      PaperCordis.Labeled.Step (PaperCordis.TypedRegistry.encodeProgram typedProgram) .leave actor typed typedAfter ∧
      InterpretedStackUpdate interpret raw rawAfter typed typedAfter actor stamp := by
  cases step with
  | leave _ _ row word view present phase stale =>
    obtain ⟨typedRow, typedWord, typedPresent, typedPhase⟩ := active row word view present phase
    refine ⟨_, .leave typed actor typedRow typedWord view typedPresent typedPhase
      (fun ready => stale ((target view).mpr ready)), ?_⟩
    exact interpreted_control_stack_update interpret stamp present typedPresent
      (.unloading word view) (.unloading typedWord view) (by rw [phase]; rfl) (by rw [typedPhase]; rfl)

/-- Interpret an actual Begin, preserving the selected view and entry code.
The empty accumulator is preserved on both sides. -/
theorem interpreted_begin_step
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    (typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D)
    (interpret : ∀ key, D → Option (V key))
    {raw rawAfter : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (actor : A) (stamp : Nat)
    (step : PaperCordis.Labeled.Step rawProgram .begin actor raw rawAfter)
    (target : ∀ view, PaperCordis.Calculus.Target raw actor view ↔
      PaperCordis.Calculus.Target typed actor view)
    (inactive : ∀ row, raw actor = some row → row.phase = .inactive →
      ∃ typedRow, typed actor = some typedRow ∧ typedRow.phase = .inactive ∧
        typedRow.component = row.component) :
    ∃ typedAfter,
      PaperCordis.Labeled.Step (PaperCordis.TypedRegistry.encodeProgram typedProgram) .begin actor typed typedAfter ∧
      InterpretedStackUpdate interpret raw rawAfter typed typedAfter actor stamp := by
  cases step with
  | begin _ _ row view present phase _ ready =>
    obtain ⟨typedRow, typedPresent, typedPhase, component⟩ := inactive row present phase
    refine ⟨_, .begin typed actor typedRow view typedPresent typedPhase
      (by simp [typedPresent]) ((target view).mp ready), ?_⟩
    exact interpreted_control_stack_update interpret stamp present typedPresent
      (.reloading row.component.entry [] view) (.reloading typedRow.component.entry [] view)
      (by rw [phase]; rfl) (by rw [typedPhase]; rfl)

/-- Lift the actual Iter landing and derive the saved-stack push. -/
theorem interpreted_iter_step
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    (typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D)
    (interpret : ∀ key, D → Option (V key))
    {raw rawAfter : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (actor : A) (stamp : Nat)
    (step : PaperCordis.Labeled.Step rawProgram .iter actor raw rawAfter)
    (target : ∀ view, PaperCordis.Calculus.Target raw actor view ↔
      PaperCordis.Calculus.Target typed actor view)
    (reloading : ∀ row code word view, raw actor = some row → row.phase = .reloading code word view →
      ∃ typedRow typedWord, typed actor = some typedRow ∧ typedRow.phase = .reloading code typedWord view)
    (landing : ∀ code middle token next, PaperCordis.Stages.Land rawProgram actor code raw middle token next →
      ∃ typedMiddle typedToken,
        PaperCordis.Stages.Land (PaperCordis.TypedRegistry.encodeProgram typedProgram)
          actor code typed typedMiddle typedToken next ∧
        InterpretedCapture interpret ⟨token, stamp⟩ ⟨typedToken, stamp⟩) :
    ∃ typedAfter,
      PaperCordis.Labeled.Step (PaperCordis.TypedRegistry.encodeProgram typedProgram) .iter actor typed typedAfter ∧
      InterpretedStackUpdate interpret raw rawAfter typed typedAfter actor stamp := by
  cases step with
  | iter _ middle _ row code word view token next present phase ready rawLand =>
    obtain ⟨typedRow, typedWord, typedPresent, typedPhase⟩ := reloading row code word view present phase
    obtain ⟨typedMiddle, typedToken, typedLand, capture⟩ := landing code middle token (some next) rawLand
    refine ⟨_, .iter typed typedMiddle actor typedRow code typedWord view typedToken next
      typedPresent typedPhase ((target view).mp ready) typedLand, ?_⟩
    exact interpreted_landing_stack_update stamp rawLand typedLand capture present typedPresent
      (.reloading next (token :: word) view) (.reloading next (typedToken :: typedWord) view) (by rw [phase]; rfl) (by rw [typedPhase]; rfl)

/-- Lift the actual Finish landing and derive the saved-stack push. -/
theorem interpreted_finish_step
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    (typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D)
    (interpret : ∀ key, D → Option (V key))
    {raw rawAfter : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (actor : A) (stamp : Nat)
    (step : PaperCordis.Labeled.Step rawProgram .finish actor raw rawAfter)
    (target : ∀ view, PaperCordis.Calculus.Target raw actor view ↔
      PaperCordis.Calculus.Target typed actor view)
    (reloading : ∀ row code word view, raw actor = some row → row.phase = .reloading code word view →
      ∃ typedRow typedWord, typed actor = some typedRow ∧ typedRow.phase = .reloading code typedWord view)
    (landing : ∀ code middle token next, PaperCordis.Stages.Land rawProgram actor code raw middle token next →
      ∃ typedMiddle typedToken,
        PaperCordis.Stages.Land (PaperCordis.TypedRegistry.encodeProgram typedProgram)
          actor code typed typedMiddle typedToken next ∧
        InterpretedCapture interpret ⟨token, stamp⟩ ⟨typedToken, stamp⟩) :
    ∃ typedAfter,
      PaperCordis.Labeled.Step (PaperCordis.TypedRegistry.encodeProgram typedProgram) .finish actor typed typedAfter ∧
      InterpretedStackUpdate interpret raw rawAfter typed typedAfter actor stamp := by
  cases step with
  | finish _ middle _ row code word view token present phase ready rawLand =>
    obtain ⟨typedRow, typedWord, typedPresent, typedPhase⟩ := reloading row code word view present phase
    obtain ⟨typedMiddle, typedToken, typedLand, capture⟩ := landing code middle token none rawLand
    refine ⟨_, .finish typed typedMiddle actor typedRow code typedWord view typedToken
      typedPresent typedPhase ((target view).mp ready) typedLand, ?_⟩
    exact interpreted_landing_stack_update stamp rawLand typedLand capture present typedPresent
      (.active (token :: word) view) (.active (typedToken :: typedWord) view) (by rw [phase]; rfl) (by rw [typedPhase]; rfl)

/-- Lift both Divert branches. An abort keeps the saved word and a
landing prepends its interpreted inverse. -/
theorem interpreted_divert_step
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    (typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D)
    (interpret : ∀ key, D → Option (V key))
    {raw rawAfter : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (actor : A) (stamp : Nat)
    (step : PaperCordis.Labeled.Step rawProgram .divert actor raw rawAfter)
    (target : ∀ view, PaperCordis.Calculus.Target raw actor view ↔
      PaperCordis.Calculus.Target typed actor view)
    (reloading : ∀ row code word view, raw actor = some row → row.phase = .reloading code word view →
      ∃ typedRow typedWord, typed actor = some typedRow ∧ typedRow.phase = .reloading code typedWord view)
    (landing : ∀ code middle token next, PaperCordis.Stages.Land rawProgram actor code raw middle token next →
      ∃ typedMiddle typedToken,
        PaperCordis.Stages.Land (PaperCordis.TypedRegistry.encodeProgram typedProgram)
          actor code typed typedMiddle typedToken next ∧
        InterpretedCapture interpret ⟨token, stamp⟩ ⟨typedToken, stamp⟩) :
    ∃ typedAfter,
      PaperCordis.Labeled.Step (PaperCordis.TypedRegistry.encodeProgram typedProgram) .divert actor typed typedAfter ∧
      InterpretedStackUpdate interpret raw rawAfter typed typedAfter actor stamp := by
  cases step with
  | divert _ middle _ row code word view tail present phase stale branch =>
    obtain ⟨typedRow, typedWord, typedPresent, typedPhase⟩ := reloading row code word view present phase
    have typedStale : ¬ PaperCordis.Calculus.Target typed actor view :=
      fun ready => stale ((target view).mpr ready)
    rcases branch with ⟨rfl, rfl⟩ | ⟨token, next, rawLand, rfl⟩
    · refine ⟨_, .divert typed typed actor typedRow code typedWord view []
        typedPresent typedPhase typedStale (Or.inl ⟨rfl, rfl⟩), ?_⟩
      exact interpreted_control_stack_update interpret stamp present typedPresent
        (.unloading ([] ++ word) view) (.unloading ([] ++ typedWord) view)
        (by rw [phase]; rfl) (by rw [typedPhase]; rfl)
    · obtain ⟨typedMiddle, typedToken, typedLand, capture⟩ := landing code middle token next rawLand
      refine ⟨_, .divert typed typedMiddle actor typedRow code typedWord view [typedToken]
        typedPresent typedPhase typedStale (Or.inr ⟨typedToken, next, typedLand, rfl⟩), ?_⟩
      exact interpreted_landing_stack_update stamp rawLand typedLand capture present typedPresent
        (.unloading ([token] ++ word) view) (.unloading ([typedToken] ++ typedWord) view)
        (by rw [phase]; rfl) (by rw [typedPhase]; rfl)

/-- Orchestration commands preserve both saved words. -/
theorem interpreted_command_stack_update
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    (interpret : ∀ key, D → Option (V key))
    {rawProgram : LivePaperProgram}
    {typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D}
    {raw rawAfter : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    {typed typedAfter : PaperCordis.TypedRegistry.RawRegistry A ops D}
    {actor : A} {rule : PaperCordis.Labeled.Rule} (stamp : Nat)
    (command : rule = .insert ∨ rule = .retire ∨ rule = .remove)
    (rawStep : PaperCordis.Labeled.Step rawProgram rule actor raw rawAfter)
    (typedStep : PaperCordis.Labeled.Step (PaperCordis.TypedRegistry.encodeProgram typedProgram)
      rule actor typed typedAfter) :
    InterpretedStackUpdate interpret raw rawAfter typed typedAfter actor stamp :=
  Or.inl ⟨PaperCordis.PartialReplayRegistry.saved_of_command rawProgram rawStep command,
    PaperCordis.PartialReplayRegistry.saved_of_command (PaperCordis.TypedRegistry.encodeProgram typedProgram)
      typedStep command⟩

/-- Interpret the actual command with the same name and declaration.
The removal guard transfers using the parent links and empty tables. -/
theorem interpreted_command_step
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    (interpret : ∀ key, D → Option (V key))
    {raw rawAfter : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    (typed : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (command : PaperCordis.OrchestrationSorting.Command A A D) (stamp : Nat)
    (step : command.Step raw rawAfter)
    (components : ∀ name, (raw name).map PaperCordis.Calculus.Fiber.component =
      (typed name).map PaperCordis.Calculus.Fiber.component)
    (parents : ∀ name, (raw name).map PaperCordis.Calculus.Fiber.parent =
      (typed name).map PaperCordis.Calculus.Fiber.parent)
    (retired : ∀ name, (raw name).map PaperCordis.Calculus.Fiber.retired =
      (typed name).map PaperCordis.Calculus.Fiber.retired)
    (inactive : ∀ name rawRow typedRow, raw name = some rawRow → typed name = some typedRow →
      rawRow.phase = .inactive → typedRow.phase = .inactive)
    (bindings : ∀ owner key, PaperCordis.StageRecovery.tableAt raw owner key = none ↔
      PaperCordis.StageRecovery.tableAt typed owner key = none) :
    command.Step typed (command.apply typed) ∧
      InterpretedStackUpdate interpret raw rawAfter typed (command.apply typed) command.actor stamp := by
  obtain ⟨enabled, rfl⟩ := step
  have absent (name : A) : raw name = none ↔ typed name = none := by
    have same := components name
    cases h : raw name <;> cases j : typed name <;> simp_all
  have typedEnabled : command.Enabled typed := by
    cases command with
    | insert name component =>
      refine ⟨(absent name).mp enabled.1, ?_, ?_⟩
      · intro parent impossible
        cases impossible
      · intro other key
        have reserved := enabled.2.2 other key
        have same := components other
        cases h : raw other <;> cases j : typed other <;> simp_all
    | retire name =>
      exact fun missing => enabled ((absent name).mpr missing)
    | remove name =>
      unfold PaperCordis.OrchestrationSorting.Command.Enabled PaperCordis.Calculus.Removable at enabled ⊢
      cases old : raw name with
      | none => simp [old] at enabled
      | some rawRow =>
        simp only [old] at enabled
        cases current : typed name with
        | none => exact False.elim (by simpa [old] using (absent name).mpr current)
        | some typedRow =>
          change PaperCordis.Calculus.Removable typed name
          unfold PaperCordis.Calculus.Removable
          rw [current]
          have flag := retired name
          rw [old, current, Option.map_some, Option.map_some, Option.some.injEq] at flag
          refine ⟨flag.symm.trans enabled.1, inactive name rawRow typedRow old current enabled.2.1, ?_, ?_⟩
          · intro key
            have empty := (bindings name key).mp (by
              simp [PaperCordis.StageRecovery.tableAt, old, enabled.2.2.1 key])
            simpa [PaperCordis.StageRecovery.tableAt, current] using empty
          · intro child
            have noChild := enabled.2.2.2 child
            have same := parents child
            cases left : raw child <;> cases right : typed child <;> simp_all
  have typedStep : command.Step typed (command.apply typed) := ⟨typedEnabled, rfl⟩
  refine ⟨typedStep, ?_⟩
  let rawProgram : LivePaperProgram := fun _ => ⟨.unit, fun _ => none⟩
  let typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D :=
    fun _ => ⟨.unit, fun _ => none⟩
  exact interpreted_command_stack_update (rawProgram := rawProgram) (typedProgram := typedProgram)
    interpret stamp (by cases command <;> simp [PaperCordis.Repairs.ExchangeReplay.commandRule])
    (PaperCordis.Repairs.ExchangeReplay.command_labeled command ⟨enabled, rfl⟩)
    (PaperCordis.Repairs.ExchangeReplay.command_labeled command typedStep)

/-- Interpret a command directly from registry correspondence and return
the correspondence after applying the same command to both sides. -/
theorem interpreted_registry_command_step
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {interpret : ∀ key, D → Option (V key)}
    {raw rawAfter : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    {typed : PaperCordis.TypedRegistry.RawRegistry A ops D}
    (command : PaperCordis.OrchestrationSorting.Command A A D) (stamp : Nat)
    (step : command.Step raw rawAfter)
    (related : InterpretedRegistry interpret raw typed) :
    command.Step typed (command.apply typed) ∧
      InterpretedRegistry interpret rawAfter (command.apply typed) ∧
      InterpretedStackUpdate interpret raw rawAfter typed (command.apply typed) command.actor stamp := by
  have fields name :
      (raw name).map PaperCordis.Calculus.Fiber.component =
        (typed name).map PaperCordis.Calculus.Fiber.component ∧
      (raw name).map PaperCordis.Calculus.Fiber.parent =
        (typed name).map PaperCordis.Calculus.Fiber.parent ∧
      (raw name).map PaperCordis.Calculus.Fiber.retired =
        (typed name).map PaperCordis.Calculus.Fiber.retired := by
    have prior := related name
    cases left : raw name <;> cases right : typed name <;>
      simp [left, right, PaperCordis.Iterators.OptionRel] at prior ⊢
    exact ⟨prior.1, prior.2.1, prior.2.2.1⟩
  obtain ⟨lifted, update⟩ := interpreted_command_step interpret typed command stamp step
    (fun name => (fields name).1) (fun name => (fields name).2.1) (fun name => (fields name).2.2)
    (by
      intro name rawRow typedRow rawFound typedFound inactive
      have prior := related name
      simp only [rawFound, typedFound, PaperCordis.Iterators.OptionRel] at prior
      have phase := prior.2.2.2.1
      rw [inactive] at phase
      cases current : typedRow.phase <;> simp_all [phaseControl])
    (by
      intro owner key
      have prior := related owner
      cases left : raw owner <;> cases right : typed owner <;>
        simp [left, right, PaperCordis.StageRecovery.tableAt, PaperCordis.Iterators.OptionRel] at prior ⊢
      rename_i rawRow typedRow
      have binding := prior.2.2.2.2 key
      cases rawValue : rawRow.table key <;> cases typedValue : typedRow.table key <;>
        simp [rawValue, typedValue] at binding ⊢)
  refine ⟨lifted, ?_, update⟩
  rw [step.2]
  exact interpreted_registry_command related command

/-- Two guarded unloads at the same actor clear the same selected word
and preserve all other words, even when their replay changes tables. -/
theorem interpreted_unload_stack_update
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    (interpret : ∀ key, D → Option (V key))
    {raw rawAfter : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    {typed typedAfter : PaperCordis.TypedRegistry.RawRegistry A ops D}
    {actor : A} (stamp : Nat)
    {rawNotes : Vestigial.CutNotes A A D}
    {typedNotes : Vestigial.CutNotes A A (PaperCordis.TypedRegistry.Scalar ops)}
    (rawStep : GuardedSuffix.Unload actor raw rawNotes rawAfter)
    (typedStep : GuardedSuffix.Unload actor typed typedNotes typedAfter) :
    InterpretedStackUpdate interpret raw rawAfter typed typedAfter actor stamp := by
  obtain ⟨rawRow, _, rawPresent, _, _, rfl⟩ := rawStep
  obtain ⟨typedRow, _, typedPresent, _, _, rfl⟩ := typedStep
  obtain ⟨_, rawReplayed, _, _, _⟩ :=
    IncarnationReplay.replay_keeps_control rawNotes.1 (rawNotes.2 actor) raw actor rawRow rawPresent
  obtain ⟨_, typedReplayed, _, _, _⟩ :=
    IncarnationReplay.replay_keeps_control typedNotes.1 (typedNotes.2 actor) typed actor typedRow typedPresent
  refine Or.inr (Or.inl ⟨?_, ?_⟩)
  · intro name
    rw [PaperCordis.PartialReplayRegistry.saved_mark _ _ _ rawReplayed, GuardedSuffix.replay_saved]
    rfl
  · intro name
    rw [PaperCordis.PartialReplayRegistry.saved_mark _ _ _ typedReplayed, GuardedSuffix.replay_saved]
    rfl

/-- Lift a guarded unload while preserving the registry correspondence.
The typed operand comes from the traced saved word at the acting row. -/
theorem interpreted_registry_unload
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {interpret : ∀ key, D → Option (V key)}
    {raw rawAfter : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    {typed : PaperCordis.TypedRegistry.RawRegistry A ops D}
    {actor : A} (stamp : Nat)
    {rawNotes : Vestigial.CutNotes A A D}
    {typedNotes : Vestigial.CutNotes A A (PaperCordis.TypedRegistry.Scalar ops)}
    (step : GuardedSuffix.Unload actor raw rawNotes rawAfter)
    (related : InterpretedRegistry interpret raw typed)
    (live : typedNotes.1 = rawNotes.1)
    (saved : GuardedSuffix.SavedWordsAgree typed typedNotes)
    (words : PaperCordis.ObservationLifting.ListRelated (InterpretedCapture interpret)
      (rawNotes.2 actor) (typedNotes.2 actor)) :
    ∃ typedAfter, GuardedSuffix.Unload actor typed typedNotes typedAfter ∧
      InterpretedRegistry interpret rawAfter typedAfter ∧
      InterpretedStackUpdate interpret raw rawAfter typed typedAfter actor stamp := by
  have source := step
  obtain ⟨rawRow, view, rawPresent, rawPhase, free, rfl⟩ := source
  have atActor := related actor
  rw [rawPresent] at atActor
  cases typedPresent : typed actor with
  | none => simp [typedPresent, PaperCordis.Iterators.OptionRel] at atActor
  | some typedRow =>
    simp only [typedPresent, PaperCordis.Iterators.OptionRel] at atActor
    have phase : typedRow.phase = .unloading ((typedNotes.2 actor).map IncarnationReplay.Capture.token) view := by
      have control := atActor.2.2.2.1
      have word := saved actor
      rw [rawPhase] at control
      cases current : typedRow.phase <;>
        simp_all [phaseControl, PaperCordis.PartialReplayRegistry.saved, PaperCordis.Calculus.Phase.accumulator]
    have components name : (raw name).map PaperCordis.Calculus.Fiber.component =
        (typed name).map PaperCordis.Calculus.Fiber.component := by
      have prior := related name
      cases left : raw name <;> cases right : typed name <;>
        simp [left, right, PaperCordis.Iterators.OptionRel] at prior ⊢
      exact prior.1
    have views name : PaperCordis.ControlFrame.viewAt raw name = PaperCordis.ControlFrame.viewAt typed name := by
      have prior := related name
      cases left : raw name <;> cases right : typed name <;>
        simp [left, right, PaperCordis.Iterators.OptionRel, PaperCordis.ControlFrame.viewAt] at prior ⊢
      have same := congrArg PaperCordis.Calculus.Phase.committed prior.2.2.2.1
      have preserves {Undo : Type} (p : PaperCordis.Calculus.Phase A A D Undo) :
          (phaseControl p).committed = p.committed := by cases p <;> rfl
      simpa only [preserves] using same
    let output := PaperCordis.Calculus.mark
      (IncarnationReplay.replay typedNotes.1 (typedNotes.2 actor) typed) actor .inactive
    have lifted : GuardedSuffix.Unload actor typed typedNotes output :=
      ⟨typedRow, view, typedPresent, phase,
        fun relied => free ((interpreted_relied_iff raw typed components views actor).mpr relied), rfl⟩
    refine ⟨output, lifted, ?_, interpreted_unload_stack_update interpret stamp step lifted⟩
    unfold output
    rw [live]
    exact interpreted_registry_mark (interpreted_registry_replay related rawNotes.1 words) actor rfl

/-- Empty-origin guarded traces have related capture annotations at every
cut when their actors and saved-word changes agree at every step. -/
theorem interpreted_trace_captures
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D} {last : Nat}
    (interpret : ∀ key, D → Option (V key))
    (raw : GuardedHistory.Trace rawProgram last)
    (typed : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram typedProgram) last)
    (actors : ∀ t, t < last → raw.actor t = typed.actor t)
    (updates : ∀ t, t < last →
      InterpretedStackUpdate interpret (raw.state t) (raw.state (t + 1))
        (typed.state t) (typed.state (t + 1)) (raw.actor t) (t + 1))
    (cut : Nat) (bounded : cut ≤ last) :
    ∀ name, PaperCordis.ObservationLifting.ListRelated (InterpretedCapture interpret)
      ((raw.notes cut).2 name) ((typed.notes cut).2 name) := by
  induction cut with
  | zero =>
    rw [raw.seed, typed.seed]
    exact fun _ => .nil
  | succ t previous =>
    have stepBound : t < last := Nat.lt_of_succ_le bounded
    rw [(raw.step t stepBound).2, (typed.step t stepBound).2]
    change ∀ name, PaperCordis.ObservationLifting.ListRelated (InterpretedCapture interpret)
      ((Vestigial.noteStep (raw.state t) (raw.state (t + 1)) (raw.actor t) (t + 1) (raw.notes t)).2 name)
      ((Vestigial.noteStep (typed.state t) (typed.state (t + 1)) (typed.actor t) (t + 1) (typed.notes t)).2 name)
    rw [← actors t stepBound]
    exact interpreted_capture_advance (interpret := interpret) _ _ _ _ _ _ _ _
      (raw.projects t (Nat.le_of_lt stepBound)) (typed.projects t (Nat.le_of_lt stepBound))
      (previous (Nat.le_of_lt stepBound)) (updates t stepBound)

/-- Assemble typed guarded steps into a trace with the original events.
The step interpretation may use the registry and capture correspondence
at the preceding cut. -/
theorem interpreted_guarded_trace
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D} {last : Nat}
    (interpret : ∀ key, D → Option (V key))
    (raw : GuardedHistory.Trace rawProgram last)
    (compatible : Nat → PaperCordis.TypedRegistry.RawRegistry A ops D → Prop)
    (initial : compatible 0 (fun _ => none))
    (liftStep : ∀ t, t < last → ∀ typed typedNotes, compatible t typed →
      (typedNotes : Vestigial.CutNotes A A (PaperCordis.TypedRegistry.Scalar ops)).1 = (raw.notes t).1 →
      GuardedSuffix.SavedWordsAgree typed typedNotes →
      (∀ name, PaperCordis.ObservationLifting.ListRelated (InterpretedCapture interpret)
        ((raw.notes t).2 name) (typedNotes.2 name)) →
      ∃ after, GuardedSuffix.Transition (PaperCordis.TypedRegistry.encodeProgram typedProgram)
        typedNotes (raw.event t) typed after ∧ compatible (t + 1) after ∧
        InterpretedStackUpdate interpret (raw.state t) (raw.state (t + 1)) typed after (raw.actor t) (t + 1))
    (presence : ∀ cut typed, compatible cut typed → ∀ name,
      raw.state cut name = none ↔ typed name = none) :
    ∃ typed : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram typedProgram) last,
      (∀ t, t < last → typed.event t = raw.event t) ∧
      ∀ t, t ≤ last → compatible t (typed.state t) ∧
        ∀ name, PaperCordis.ObservationLifting.ListRelated (InterpretedCapture interpret)
          ((raw.notes t).2 name) ((typed.notes t).2 name) := by
  have build (limit : Nat) (bound : limit ≤ last) :
      ∃ trace : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram typedProgram) limit,
        (∀ t, t < limit → trace.event t = raw.event t) ∧
        ∀ t, t ≤ limit → compatible t (trace.state t) ∧
          ∀ name, PaperCordis.ObservationLifting.ListRelated (InterpretedCapture interpret)
            ((raw.notes t).2 name) ((trace.notes t).2 name) := by
    induction limit with
    | zero =>
      refine ⟨⟨fun _ _ => none, fun _ => (fun _ => none, fun _ => []), raw.event,
        rfl, rfl, fun t impossible => False.elim (Nat.not_lt_zero t impossible)⟩,
        fun t impossible => False.elim (Nat.not_lt_zero t impossible), ?_⟩
      intro t bounded
      obtain rfl : t = 0 := Nat.eq_zero_of_le_zero bounded
      refine ⟨initial, ?_⟩
      rw [raw.seed]
      exact fun _ => .nil
    | succ t previous =>
      have inside : t < last := Nat.lt_of_succ_le bound
      obtain ⟨trace, events, cuts⟩ := previous (Nat.le_of_lt inside)
      obtain ⟨current, words⟩ := cuts t (Nat.le_refl _)
      have births : (trace.notes t).1 = (raw.notes t).1 :=
        (guarded_birth_stamps_agree raw trace t (Nat.le_of_lt inside) (Nat.le_refl _)
          (fun i hi => presence i _ (cuts i hi).1)).symm
      have projected := trace.projects t (Nat.le_refl _)
      obtain ⟨after, transition, next, update⟩ := liftStep t inside _ _ current births projected words
      let notes := Vestigial.noteStep (trace.state t) after (raw.actor t) (t + 1) (trace.notes t)
      have nextStep : GuardedSuffix.Step (PaperCordis.TypedRegistry.encodeProgram typedProgram)
          (raw.event t) (t + 1) (trace.state t) (trace.notes t) after notes :=
        ⟨transition, rfl⟩
      let extended := trace.extendAt (Nat.le_refl t) nextStep
      refine ⟨extended, ?_, ?_⟩
      · intro i hi
        change (if i < t then trace.event i else raw.event t) = raw.event i
        by_cases previousCut : i < t
        · rw [if_pos previousCut, events i previousCut]
        · obtain rfl : i = t := by omega
          rw [if_neg previousCut]
      · intro i hi
        by_cases previousCut : i ≤ t
        · simpa only [extended, GuardedHistory.Trace.extendAt, if_pos previousCut] using cuts i previousCut
        · obtain rfl : i = t + 1 := by omega
          simp only [extended, GuardedHistory.Trace.extendAt, if_neg previousCut]
          refine ⟨next, ?_⟩
          rw [(raw.step t inside).2]
          exact interpreted_capture_advance (interpret := interpret) _ _ _ _ _ _ _ _
            (raw.projects t (Nat.le_of_lt inside)) projected words update
  exact build last (Nat.le_refl _)

omit [DecidableEq α] in
/-- Registry correspondence preserves which installed views are targets. -/
theorem interpreted_registry_target
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {interpret : ∀ key, D → Option (V key)}
    {raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    {typed : PaperCordis.TypedRegistry.RawRegistry A ops D}
    (related : InterpretedRegistry interpret raw typed) (actor : A) (view : PaperCordis.Calculus.View A A) :
    PaperCordis.Calculus.Target raw actor view ↔ PaperCordis.Calculus.Target typed actor view := by
  exact interpreted_target_iff raw typed
    (by
      intro name
      have row := related name
      cases left : raw name <;> cases right : typed name <;>
        simp [left, right, PaperCordis.Iterators.OptionRel] at row ⊢
      exact row.1)
    (by
      intro name
      have row := related name
      cases left : raw name <;> cases right : typed name <;>
        simp [left, right, PaperCordis.Iterators.OptionRel] at row ⊢
      exact row.2.2.1)
    (by
      intro name
      have row := related name
      cases left : raw name <;> cases right : typed name <;>
        simp [left, right, PaperCordis.Iterators.OptionRel] at row ⊢
      have control := row.2.2.2.1
      rename_i rawRow typedRow
      cases rawMode : rawRow.phase <;> cases typedMode : typedRow.phase <;>
        simp_all [phaseControl, PaperCordis.Calculus.Phase.available])
    (by
      intro owner key
      have row := related owner
      cases left : raw owner <;> cases right : typed owner <;>
        simp [left, right, PaperCordis.StageRecovery.tableAt, PaperCordis.Iterators.OptionRel] at row ⊢
      rename_i rawRow typedRow
      have binding := row.2.2.2.2 key
      cases rawValue : rawRow.table key <;> cases typedValue : typedRow.table key <;>
        simp [rawValue, typedValue] at binding ⊢)
    actor view

omit [DecidableEq α] in
/-- The typed endpoint of a quiet raw execution is quiet. -/
theorem interpreted_registry_quiet
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {interpret : ∀ key, D → Option (V key)}
    {raw : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    {typed : PaperCordis.TypedRegistry.RawRegistry A ops D}
    (related : InterpretedRegistry interpret raw typed)
    (quiet : PaperCordis.Progress.Quiet raw) :
    PaperCordis.Progress.Quiet typed := by
  intro name row present
  have prior := related name
  rw [present] at prior
  cases found : raw name with
  | none => simp [found, PaperCordis.Iterators.OptionRel] at prior
  | some rawRow =>
    rw [found] at prior
    have control := prior.2.2.2.1
    have quietRow := quiet name rawRow found
    cases rawPhase : rawRow.phase <;> cases typedPhase : row.phase <;> rw [rawPhase, typedPhase] at control <;>
      simp [phaseControl] at control
    all_goals simp only [rawPhase] at quietRow
    · exact fun view ready => quietRow view ((interpreted_registry_target related name view).mpr ready)
    · rw [control] at quietRow
      exact (interpreted_registry_target related name _).mp quietRow

/-- Lift an ordinary lifecycle rule from related registries. A reached
primitive supplies its typed landing, capture, and interpreted output. -/
theorem interpreted_registry_lifecycle
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D}
    {interpret : ∀ key, D → Option (V key)}
    {raw rawAfter : PaperCordis.Calculus.Registry A A D D (PaperCordis.Stages.Inverse A A D) D}
    {typed : PaperCordis.TypedRegistry.RawRegistry A ops D}
    {actor : A} {kind : LegalHistory.Lifecycle} (stamp : Nat)
    (ordinary : kind ≠ .unload)
    (step : PaperCordis.Labeled.Step rawProgram kind.rule actor raw rawAfter)
    (related : InterpretedRegistry interpret raw typed)
    (landing : ∀ code middle token next, PaperCordis.Stages.Land rawProgram actor code raw middle token next →
      ∃ typedMiddle typedToken,
        PaperCordis.Stages.Land (PaperCordis.TypedRegistry.encodeProgram typedProgram)
          actor code typed typedMiddle typedToken next ∧
        InterpretedCapture interpret ⟨token, stamp⟩ ⟨typedToken, stamp⟩ ∧
        InterpretedRegistry interpret middle typedMiddle) :
    ∃ typedAfter,
      PaperCordis.Labeled.Step (PaperCordis.TypedRegistry.encodeProgram typedProgram) kind.rule actor typed typedAfter ∧
      InterpretedRegistry interpret rawAfter typedAfter ∧
      InterpretedStackUpdate interpret raw rawAfter typed typedAfter actor stamp := by
  have sameTarget view := interpreted_registry_target related actor view
  have corresponding {row} (present : raw actor = some row) :
      ∃ typedRow, typed actor = some typedRow ∧ row.component = typedRow.component ∧
        phaseControl row.phase = phaseControl typedRow.phase := by
    have prior := related actor
    rw [present] at prior
    cases found : typed actor with
    | none => simp [found, PaperCordis.Iterators.OptionRel] at prior
    | some typedRow =>
      simp only [found, PaperCordis.Iterators.OptionRel] at prior
      exact ⟨typedRow, rfl, prior.1, prior.2.2.2.1⟩
  have loading {row code word view} (present : raw actor = some row)
      (phase : row.phase = .reloading code word view) :
      ∃ typedRow typedWord, typed actor = some typedRow ∧ typedRow.phase = .reloading code typedWord view := by
    obtain ⟨typedRow, found, _, control⟩ := corresponding present
    rw [phase] at control
    cases current : typedRow.phase <;> simp_all [phaseControl]
  cases kind
  case unload => exact False.elim (ordinary rfl)
  case begin =>
    cases step with
    | begin _ _ row view present phase _ ready =>
      obtain ⟨typedRow, found, component, control⟩ := corresponding present
      have inactive : typedRow.phase = .inactive := by
        rw [phase] at control
        cases current : typedRow.phase <;> simp_all [phaseControl]
      refine ⟨_, .begin typed actor typedRow view found inactive (by simp [found]) ((sameTarget view).mp ready), ?_, ?_⟩
      · apply interpreted_registry_mark related
        simp [phaseControl, component]
      · exact interpreted_control_stack_update interpret stamp present found _ _
          (by rw [phase]; rfl) (by rw [inactive]; rfl)
  case leave =>
    cases step with
    | leave _ _ row word view present phase stale =>
      obtain ⟨typedRow, found, _, control⟩ := corresponding present
      have active : ∃ typedWord, typedRow.phase = .active typedWord view := by
        rw [phase] at control
        cases current : typedRow.phase <;> simp_all [phaseControl]
      obtain ⟨typedWord, activePhase⟩ := active
      exact ⟨_, .leave typed actor typedRow typedWord view found activePhase
        (fun ready => stale ((sameTarget view).mpr ready)),
        interpreted_registry_mark related actor rfl,
        interpreted_control_stack_update interpret stamp present found _ _
          (by rw [phase]; rfl) (by rw [activePhase]; rfl)⟩
  case iter =>
    cases step with
    | iter _ middle _ row code word view token next present phase ready rawLand =>
      obtain ⟨typedRow, typedWord, found, typedPhase⟩ := loading present phase
      obtain ⟨typedMiddle, typedToken, typedLand, capture, output⟩ := landing code middle token (some next) rawLand
      exact ⟨_, .iter typed typedMiddle actor typedRow code typedWord view typedToken next
        found typedPhase ((sameTarget view).mp ready) typedLand,
        interpreted_registry_mark output actor rfl,
        interpreted_landing_stack_update stamp rawLand typedLand capture present found _ _
          (by rw [phase]; rfl) (by rw [typedPhase]; rfl)⟩
  case finish =>
    cases step with
    | finish _ middle _ row code word view token present phase ready rawLand =>
      obtain ⟨typedRow, typedWord, found, typedPhase⟩ := loading present phase
      obtain ⟨typedMiddle, typedToken, typedLand, capture, output⟩ := landing code middle token none rawLand
      exact ⟨_, .finish typed typedMiddle actor typedRow code typedWord view typedToken
        found typedPhase ((sameTarget view).mp ready) typedLand,
        interpreted_registry_mark output actor rfl,
        interpreted_landing_stack_update stamp rawLand typedLand capture present found _ _
          (by rw [phase]; rfl) (by rw [typedPhase]; rfl)⟩
  case divert =>
    cases step with
    | divert _ middle _ row code word view tail present phase stale branch =>
      obtain ⟨typedRow, typedWord, found, typedPhase⟩ := loading present phase
      have typedStale := fun ready => stale ((sameTarget view).mpr ready)
      rcases branch with ⟨rfl, rfl⟩ | ⟨token, next, rawLand, rfl⟩
      · exact ⟨_, .divert typed typed actor typedRow code typedWord view []
          found typedPhase typedStale (Or.inl ⟨rfl, rfl⟩), interpreted_registry_mark related actor rfl,
          interpreted_control_stack_update interpret stamp present found _ _
            (by rw [phase]; rfl) (by rw [typedPhase]; rfl)⟩
      · obtain ⟨typedMiddle, typedToken, typedLand, capture, output⟩ := landing code middle token next rawLand
        exact ⟨_, .divert typed typedMiddle actor typedRow code typedWord view [typedToken]
          found typedPhase typedStale (Or.inr ⟨typedToken, next, typedLand, rfl⟩),
          interpreted_registry_mark output actor rfl,
          interpreted_landing_stack_update stamp rawLand typedLand capture present found _ _
            (by rw [phase]; rfl) (by rw [typedPhase]; rfl)⟩

/-- Build the typed trace using registry correspondence. Commands and
guarded unloads are interpreted here. The local premise covers the other
lifecycle rules. -/
theorem interpreted_registry_trace
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D} {last : Nat}
    (interpret : ∀ key, D → Option (V key))
    (raw : GuardedHistory.Trace rawProgram last)
    (program : ProgramInterpretation interpret rawProgram typedProgram) :
    ∃ typed : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram typedProgram) last,
      (∀ t, t < last → typed.event t = raw.event t) ∧
      ∀ t, t ≤ last → InterpretedRegistry interpret (raw.state t) (typed.state t) ∧
        ∀ name, PaperCordis.ObservationLifting.ListRelated (InterpretedCapture interpret)
          ((raw.notes t).2 name) ((typed.notes t).2 name) := by
  apply interpreted_guarded_trace interpret raw (fun t typed => InterpretedRegistry interpret (raw.state t) typed)
  · rw [raw.start]
    exact fun _ => True.intro
  · intro t bounded typed notes related live saved words
    have source := (raw.step t bounded).1
    cases event : raw.event t with
    | command cmd =>
      rw [event] at source
      obtain ⟨lifted, output, update⟩ := interpreted_registry_command_step cmd (t + 1) source related
      refine ⟨_, lifted, output, ?_⟩
      unfold GuardedHistory.Trace.actor
      rw [event]
      exact update
    | lifecycle kind actor =>
      rw [event] at source
      have acting : raw.actor t = actor := by simp [GuardedHistory.Trace.actor, event, Vestigial.eventActor]
      cases kind
      case unload =>
        obtain ⟨after, lifted, output, update⟩ :=
          interpreted_registry_unload (t + 1) source related live saved (words actor)
        exact ⟨after, lifted, output, by simpa only [acting] using update⟩
      all_goals
        obtain ⟨after, lifted, output, update⟩ :=
          interpreted_registry_lifecycle (typedProgram := typedProgram) (t + 1) (by decide) source related
            (fun _ _ _ _ land => interpreted_registry_landing program related (t + 1) land)
        exact ⟨after, lifted, output, by simpa only [acting] using update⟩
  · intro t typed related name
    have atName := related name
    cases left : raw.state t name <;> cases right : typed name <;>
      simp [left, right, PaperCordis.Iterators.OptionRel] at atName ⊢

/-- Exact binding representation by a partial, key-dependent interpretation
of the runtime values. -/
def RepresentsTypedTables {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    (interpret : ∀ key, D → Option (V key)) (rows : Cordis.RealmSource.Rows α)
    (state : PaperCordis.TypedRegistry.RawRegistry A ops D) : Prop :=
  ∀ owner key, PaperCordis.Iterators.OptionRel
    (fun datum scalar => ∃ value, interpret key datum = some value ∧
      scalar = PaperCordis.TypedCoeffectReplay.pack key value)
    (Cordis.PaperReplayFactor.bindingAt rows owner key)
    (PaperCordis.StageRecovery.tableAt state owner key)

/-- Registry correspondence yields the typed endpoint premise directly
from the raw runtime binding reader. -/
theorem interpreted_runtime_bindings
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {interpret : ∀ key, D → Option (V key)}
    (callbacks : Callbacks α) (rows : Cordis.RealmSource.Rows α)
    (represented : Represents callbacks rows)
    (full : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (visible : Cordis.PaperAccumulator.normalize full = decode callbacks rows)
    {typed : PaperCordis.TypedRegistry.RawRegistry A ops D}
    (related : InterpretedRegistry interpret (registry full) typed) :
    RepresentsTypedTables interpret rows typed := by
  intro owner key
  rw [← guarded_cut_binding callbacks rows represented full visible owner key]
  exact interpreted_registry_tables related owner key

/-- A represented runtime history and its typed interpretation address
every external command to the same incarnation, including after raw-name
reuse. This compares the actual command words before episode excision. -/
theorem interpreted_orchestration_input
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D} {last : Nat}
    (interpret : ∀ key, D → Option (V key))
    (raw : GuardedHistory.Trace rawProgram last)
    (typed : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram typedProgram) last)
    (events : ∀ t, t < last → typed.event t = raw.event t)
    (related : ∀ t, t ≤ last → InterpretedRegistry interpret (raw.state t) (typed.state t)) :
    PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput raw =
      PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput typed := by
  have components (t : Nat) (bounded : t ≤ last) (name : A) :
      (raw.state t name).map PaperCordis.Calculus.Fiber.component =
        (typed.state t name).map PaperCordis.Calculus.Fiber.component := by
    have row := related t bounded name
    cases first : raw.state t name <;> cases second : typed.state t name <;>
      simp_all [PaperCordis.Iterators.OptionRel]
  have stamps (t : Nat) (bounded : t ≤ last) :=
    guarded_birth_stamps_agree raw typed t bounded bounded (fun i earlier name => by
      have same := components i (Nat.le_trans earlier bounded) name
      cases first : raw.state i name <;> cases second : typed.state i name <;> simp_all)
  exact PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput_of_representation
    raw typed (fun t bounded => (events t bounded).symm) stamps components

/-- A quiet guarded runtime history yields a quiet typed history and the
typed binding representation needed for episode excision and confluence. -/
theorem interpreted_quiet_runtime_trace
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D} {last : Nat}
    (interpret : ∀ key, D → Option (V key))
    (raw : GuardedHistory.Trace rawProgram last)
    (program : ProgramInterpretation interpret rawProgram typedProgram)
    (quiet : PaperCordis.Progress.Quiet (raw.state last))
    (callbacks : Callbacks α) (rows : Cordis.RealmSource.Rows α)
    (represented : Represents callbacks rows)
    (full : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (visible : Cordis.PaperAccumulator.normalize full = decode callbacks rows)
    (endpoint : raw.state last = registry full) :
    ∃ typed : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram typedProgram) last,
      (∀ t, t < last → typed.event t = raw.event t) ∧
      (∀ t, t ≤ last → InterpretedRegistry interpret (raw.state t) (typed.state t) ∧
        ∀ name, PaperCordis.ObservationLifting.ListRelated (InterpretedCapture interpret)
          ((raw.notes t).2 name) ((typed.notes t).2 name)) ∧
      PaperCordis.Progress.Quiet (typed.state last) ∧ RepresentsTypedTables interpret rows (typed.state last) ∧
      PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput raw =
        PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput typed := by
  obtain ⟨typed, events, related⟩ := interpreted_registry_trace interpret raw program
  have lastRelated := (related last (Nat.le_refl _)).1
  exact ⟨typed, events, related, interpreted_registry_quiet lastRelated quiet,
    interpreted_runtime_bindings callbacks rows represented full visible (endpoint ▸ lastRelated),
    interpreted_orchestration_input interpret raw typed events (fun t bounded => (related t bounded).1)⟩

/-- State the resulting observation directly on runtime binding readers. -/
def RuntimeTableAgreement {V : A → Type} (observe : ∀ key, Setoid (V key))
    (interpret : ∀ key, D → Option (V key))
    (left right : Cordis.RealmSource.Rows α) : Prop :=
  ∃ names : PaperCordis.Renaming.Permutation A, ∀ owner key,
    PaperCordis.Iterators.OptionRel (fun a b => ∃ leftValue rightValue,
      interpret key a = some leftValue ∧ interpret key b = some rightValue ∧
        (observe key).r leftValue rightValue)
      (Cordis.PaperReplayFactor.bindingAt left owner key)
      (Cordis.PaperReplayFactor.bindingAt right (names.toFun owner) key)

/-- Transfer the repaired Theorem 80 endpoint agreement to the runtime
binding readers. The partial, key-dependent interpretation is required
to succeed at present bindings, and the table relation preserves absence. -/
theorem typed_endpoint_agreement_to_runtime
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    (observe : ∀ key, Setoid (V key)) (interpret : ∀ key, D → Option (V key))
    (leftRows rightRows : Cordis.RealmSource.Rows α)
    (left right : PaperCordis.TypedRegistry.RawRegistry A ops D)
    (leftBindings : RepresentsTypedTables interpret leftRows left)
    (rightBindings : RepresentsTypedTables interpret rightRows right)
    (agreement : PaperCordis.Repairs.GuardedConfluence.EndpointAgreement observe left right) :
    RuntimeTableAgreement observe interpret leftRows rightRows := by
  obtain ⟨names, compared⟩ := agreement.tables observe
  refine ⟨names, ?_⟩
  intro owner key
  have atKey := compared owner key
  have leftAt := leftBindings owner key
  have rightAt := rightBindings (names.toFun owner) key
  cases leftRaw : Cordis.PaperReplayFactor.bindingAt leftRows owner key <;>
    cases rightRaw : Cordis.PaperReplayFactor.bindingAt rightRows (names.toFun owner) key <;>
    cases leftTyped : PaperCordis.StageRecovery.tableAt left owner key <;>
    cases rightTyped : PaperCordis.StageRecovery.tableAt right (names.toFun owner) key <;>
    simp only [leftRaw, rightRaw, leftTyped, rightTyped, PaperCordis.Iterators.OptionRel] at leftAt rightAt atKey ⊢ <;>
    try trivial
  obtain ⟨leftValue, leftRead, rfl⟩ := leftAt
  obtain ⟨rightValue, rightRead, rfl⟩ := rightAt
  exact ⟨leftValue, rightValue, leftRead, rightRead,
    (PaperCordis.TypedCoeffectReplay.packed_related observe key leftValue rightValue).mp atKey⟩

/-- A certified schedule path between two reductions gives the table
comparison on the original source binding readers. -/
theorem runtime_tables_of_schedule_path
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {program : D → PaperCordis.TypedRegistry.Instruction A ops D} {length : Nat}
    (observe : ∀ key, Setoid (V key)) (interpret : ∀ key, D → Option (V key))
    {leftRows rightRows : Cordis.RealmSource.Rows α}
    {left right leftPruned rightPruned : PaperCordis.TypedRegistry.RawRegistry A ops D}
    {first second : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram program) length}
    (leftBindings : RepresentsTypedTables interpret leftRows left)
    (rightBindings : RepresentsTypedTables interpret rightRows right)
    (leftErased : GuardedHistory.VestigeErasures left leftPruned)
    (rightErased : GuardedHistory.VestigeErasures right rightPruned)
    (leftRelated : @PaperCordis.StageSimulation.Related A A (PaperCordis.TypedRegistry.Scalar ops) D _
      (PaperCordis.TypedCoeffectReplay.setoid observe) Eq leftPruned (first.state length))
    (rightRelated : @PaperCordis.StageSimulation.Related A A (PaperCordis.TypedRegistry.Scalar ops) D _
      (PaperCordis.TypedCoeffectReplay.setoid observe) Eq rightPruned (second.state length))
    (path : @PaperCordis.Repairs.GuardedCompleteAlignment.ScheduleAlignmentPath A A D _ _ V ops program
      (PaperCordis.TypedCoeffectReplay.setoid observe) length first second) :
    RuntimeTableAgreement observe interpret leftRows rightRows :=
  typed_endpoint_agreement_to_runtime observe interpret leftRows rightRows left right
    leftBindings rightBindings (PaperCordis.Repairs.GuardedConfluence.compare_endpoints_of_schedule_path
      observe leftErased rightErased leftRelated rightRelated path)

/-- Normalize a represented quiet runtime history in the original name
set, then compare the certified endpoint directly to the source readers. -/
theorem normalize_canonical_from_runtime
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {program : D → PaperCordis.TypedRegistry.Instruction A ops D} {last : Nat}
    (observe : ∀ key, Setoid (V key)) (interpret : ∀ key, D → Option (V key))
    (raw : GuardedHistory.Trace rawProgram last)
    (meaning : ProgramInterpretation interpret rawProgram program)
    (quiet : PaperCordis.Progress.Quiet (raw.state last))
    (callbacks : Callbacks α) (rows : Cordis.RealmSource.Rows α)
    (represented : Represents callbacks rows)
    (full : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (visible : Cordis.PaperAccumulator.normalize full = decode callbacks rows)
    (endpoint : raw.state last = registry full)
    (stable : PaperCordis.Repairs.GuardedLandingMatching.ChildContinuations
      (PaperCordis.TypedRegistry.encodeProgram program))
    (recovery : PaperCordis.PaperEffectEquations.ValueOperationWitness ops)
    (commutative : ∀ key, PaperCordis.PaperObservationEquations.CommutativeKey ops
      (PaperCordis.PartialCoeffectIndependenceContracts.tableSetoid observe (fun _ => True)) key)
    (respect : ∀ key, PaperCordis.PaperObservationEquations.OperationRespects ops key (observe key).r) :
    letI : Setoid (PaperCordis.TypedRegistry.Scalar ops) := PaperCordis.TypedCoeffectReplay.setoid observe
    ∃ (typed : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram program) last)
      (length : Nat) (reduced moved : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram program) length)
      (expand : Nat → Nat),
      (∀ cut, cut < last → typed.event cut = raw.event cut) ∧
      length ≤ last ∧ GuardedHistory.RetainedEvents typed reduced expand ∧
      GuardedCanonicalSchedule.Canonical (GuardedBirthAddresses.orchestrationInput reduced) moved ∧
      PaperCordis.Repairs.GuardedCompleteAlignment.ScheduleAlignmentPath reduced moved ∧
      GuardedHistory.originalRoots moved = GuardedHistory.originalRoots raw ∧
      ∃ names : PaperCordis.Renaming.Permutation A, ∀ owner key,
        PaperCordis.Iterators.OptionRel
          (fun datum scalar => ∃ value, interpret key datum = some value ∧
            (PaperCordis.TypedCoeffectReplay.setoid observe).r
              (PaperCordis.TypedCoeffectReplay.pack key value) scalar)
          (Cordis.PaperReplayFactor.bindingAt rows owner key)
          (PaperCordis.StageRecovery.tableAt (moved.state length) (names.toFun owner) key) := by
  obtain ⟨typed, events, _, typedQuiet, bindings, input⟩ :=
    interpreted_quiet_runtime_trace interpret raw meaning quiet callbacks rows represented full visible endpoint
  obtain ⟨certificate⟩ := GuardedCanonicalSchedule.normalization_certificate
    typed typedQuiet stable observe ⟨recovery, commutative, respect⟩
  have rootWord : GuardedHistory.originalRoots typed = GuardedHistory.originalRoots raw := by
    rw [GuardedCanonicalSchedule.originalRoots_of_input typed, GuardedCanonicalSchedule.originalRoots_of_input raw, input]
  obtain ⟨names, tables⟩ := certificate.endpoint.tables observe
  refine ⟨typed, certificate.length, certificate.reduced, certificate.result, certificate.expand,
    events, certificate.bounded, certificate.retained, certificate.canonical, certificate.path,
    certificate.roots.trans rootWord, names, ?_⟩
  intro owner key
  have binding := bindings owner key
  have table := tables owner key
  cases rawAt : Cordis.PaperReplayFactor.bindingAt rows owner key <;>
    cases typedAt : PaperCordis.StageRecovery.tableAt (typed.state last) owner key <;>
    cases movedAt : PaperCordis.StageRecovery.tableAt (certificate.result.state certificate.length) (names.toFun owner) key <;>
    simp only [rawAt, typedAt, movedAt, PaperCordis.Iterators.OptionRel] at binding table ⊢ <;>
    try trivial
  obtain ⟨value, read, rfl⟩ := binding
  exact ⟨value, read, table⟩

/-- Compare original runtime bindings when their typed surviving histories
have the same addressed commands. Both permitted endpoint erasures take
place in the typed registries, and the conclusion reads the original rows. -/
theorem runtime_tables_of_surviving_histories
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {program : D → PaperCordis.TypedRegistry.Instruction A ops D}
    (observe : ∀ key, Setoid (V key)) (interpret : ∀ key, D → Option (V key))
    {leftRows rightRows : Cordis.RealmSource.Rows α}
    {left right leftPruned rightPruned : PaperCordis.TypedRegistry.RawRegistry A ops D}
    (leftBindings : RepresentsTypedTables interpret leftRows left)
    (rightBindings : RepresentsTypedTables interpret rightRows right)
    {leftLength rightLength : Nat}
    (first : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram program) leftLength)
    (second : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram program) rightLength)
    (leftErased : GuardedHistory.VestigeErasures left leftPruned)
    (rightErased : GuardedHistory.VestigeErasures right rightPruned)
    (leftRelated : @PaperCordis.StageSimulation.Related A A (PaperCordis.TypedRegistry.Scalar ops) D _
      (PaperCordis.TypedCoeffectReplay.setoid observe) Eq leftPruned (first.state leftLength))
    (rightRelated : @PaperCordis.StageSimulation.Related A A (PaperCordis.TypedRegistry.Scalar ops) D _
      (PaperCordis.TypedCoeffectReplay.setoid observe) Eq rightPruned (second.state rightLength))
    (stable : PaperCordis.Repairs.GuardedLandingMatching.ChildContinuations (PaperCordis.TypedRegistry.encodeProgram program))
    (firstOpen : ¬ Nonempty (GuardedHistory.ClosedEpisode first))
    (secondOpen : ¬ Nonempty (GuardedHistory.ClosedEpisode second))
    (firstQuiet : PaperCordis.Progress.Quiet (first.state leftLength))
    (secondQuiet : PaperCordis.Progress.Quiet (second.state rightLength))
    (input : PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput first =
      PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput second)
    (recovery : PaperCordis.PaperEffectEquations.ValueOperationWitness ops)
    (commutative : ∀ key, PaperCordis.PaperObservationEquations.CommutativeKey ops
      (PaperCordis.PartialCoeffectIndependenceContracts.tableSetoid observe (fun _ => True)) key)
    (respect : ∀ key, PaperCordis.PaperObservationEquations.OperationRespects ops key (observe key).r) :
    RuntimeTableAgreement observe interpret leftRows rightRows ∧
      (PaperCordis.Repairs.GuardedAddressSchedule.addressedEvents first).Perm
        (PaperCordis.Repairs.GuardedAddressSchedule.addressedEvents second) := by
  obtain ⟨agreement, occurrences⟩ := PaperCordis.Repairs.GuardedConfluence.compare_surviving_endpoints
    observe first second leftErased rightErased leftRelated rightRelated stable firstOpen secondOpen
    firstQuiet secondQuiet input recovery commutative respect
  exact ⟨typed_endpoint_agreement_to_runtime observe interpret leftRows rightRows left right
    leftBindings rightBindings agreement, occurrences⟩

/-- Apply checked episode excision to both original quiet typed histories
before comparing their runtime bindings. The input premise compares the
addressed commands of quiet, open reductions that retain original events. -/
theorem runtime_tables_after_episode_excision
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {program : D → PaperCordis.TypedRegistry.Instruction A ops D}
    (observe : ∀ key, Setoid (V key)) (interpret : ∀ key, D → Option (V key))
    {leftRows rightRows : Cordis.RealmSource.Rows α} {leftLength rightLength : Nat}
    (first : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram program) leftLength)
    (second : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram program) rightLength)
    (leftBindings : RepresentsTypedTables interpret leftRows (first.state leftLength))
    (rightBindings : RepresentsTypedTables interpret rightRows (second.state rightLength))
    (firstQuiet : PaperCordis.Progress.Quiet (first.state leftLength))
    (secondQuiet : PaperCordis.Progress.Quiet (second.state rightLength))
    (stable : PaperCordis.Repairs.GuardedLandingMatching.ChildContinuations (PaperCordis.TypedRegistry.encodeProgram program))
    (recovery : PaperCordis.PaperEffectEquations.ValueOperationWitness ops)
    (commutative : ∀ key, PaperCordis.PaperObservationEquations.CommutativeKey ops
      (PaperCordis.PartialCoeffectIndependenceContracts.tableSetoid observe (fun _ => True)) key)
    (respect : ∀ key, PaperCordis.PaperObservationEquations.OperationRespects ops key (observe key).r)
    (input : ∀ {l r : Nat}
      (left : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram program) l)
      (right : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram program) r)
      (leftExpand rightExpand : Nat → Nat),
      GuardedHistory.RetainedEvents first left leftExpand →
      GuardedHistory.RetainedEvents second right rightExpand →
      (¬ Nonempty (GuardedHistory.ClosedEpisode left)) →
      (¬ Nonempty (GuardedHistory.ClosedEpisode right)) →
      PaperCordis.Progress.Quiet (left.state l) → PaperCordis.Progress.Quiet (right.state r) →
      ∀ leftPruned rightPruned,
      GuardedHistory.VestigeErasures (first.state leftLength) leftPruned →
      GuardedHistory.VestigeErasures (second.state rightLength) rightPruned →
      @PaperCordis.StageSimulation.Related A A (PaperCordis.TypedRegistry.Scalar ops) D _
        (PaperCordis.TypedCoeffectReplay.setoid observe) Eq leftPruned (left.state l) →
      @PaperCordis.StageSimulation.Related A A (PaperCordis.TypedRegistry.Scalar ops) D _
        (PaperCordis.TypedCoeffectReplay.setoid observe) Eq rightPruned (right.state r) →
      PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput left =
        PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput right) :
    RuntimeTableAgreement observe interpret leftRows rightRows := by
  obtain ⟨_, left, leftExpand, _, leftOpen, leftRetained, _, _, leftQuiet, _, _, leftErased, leftRelated⟩ :=
    GuardedHistory.eliminate_closed_episodes first firstQuiet observe recovery commutative respect
  obtain ⟨_, right, rightExpand, _, rightOpen, rightRetained, _, _, rightQuiet, _, _, rightErased, rightRelated⟩ :=
    GuardedHistory.eliminate_closed_episodes second secondQuiet observe recovery commutative respect
  have same := input left right leftExpand rightExpand leftRetained rightRetained leftOpen rightOpen
    leftQuiet rightQuiet _ _ leftErased rightErased leftRelated rightRelated
  exact (runtime_tables_of_surviving_histories observe interpret leftBindings rightBindings left right
    leftErased rightErased leftRelated rightRelated stable leftOpen rightOpen leftQuiet rightQuiet
    same recovery commutative respect).1

/-- Apply repaired confluence directly to two quiet raw guarded histories
and read the resulting table comparison from the original runtime rows. -/
theorem runtime_tables_of_quiet_guarded_histories
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {program : D → PaperCordis.TypedRegistry.Instruction A ops D}
    (observe : ∀ key, Setoid (V key)) (interpret : ∀ key, D → Option (V key))
    (meaning : ProgramInterpretation interpret rawProgram program)
    {leftLength rightLength : Nat}
    (rawLeft : GuardedHistory.Trace rawProgram leftLength)
    (rawRight : GuardedHistory.Trace rawProgram rightLength)
    (leftQuiet : PaperCordis.Progress.Quiet (rawLeft.state leftLength))
    (rightQuiet : PaperCordis.Progress.Quiet (rawRight.state rightLength))
    (callbacks : Callbacks α) (leftRows rightRows : Cordis.RealmSource.Rows α)
    (leftRep : Represents callbacks leftRows) (rightRep : Represents callbacks rightRows)
    (leftFull rightFull : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (leftVisible : Cordis.PaperAccumulator.normalize leftFull = decode callbacks leftRows)
    (rightVisible : Cordis.PaperAccumulator.normalize rightFull = decode callbacks rightRows)
    (leftEndpoint : rawLeft.state leftLength = registry leftFull)
    (rightEndpoint : rawRight.state rightLength = registry rightFull)
    (stable : PaperCordis.Repairs.GuardedLandingMatching.ChildContinuations (PaperCordis.TypedRegistry.encodeProgram program))
    (recovery : PaperCordis.PaperEffectEquations.ValueOperationWitness ops)
    (commutative : ∀ key, PaperCordis.PaperObservationEquations.CommutativeKey ops
      (PaperCordis.PartialCoeffectIndependenceContracts.tableSetoid observe (fun _ => True)) key)
    (respect : ∀ key, PaperCordis.PaperObservationEquations.OperationRespects ops key (observe key).r)
    (input : ∀
      (first : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram program) leftLength)
      (second : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram program) rightLength),
      (∀ t, t < leftLength → first.event t = rawLeft.event t) →
      (∀ t, t < rightLength → second.event t = rawRight.event t) →
      (∀ t, t ≤ leftLength → InterpretedRegistry interpret (rawLeft.state t) (first.state t)) →
      (∀ t, t ≤ rightLength → InterpretedRegistry interpret (rawRight.state t) (second.state t)) →
      PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput rawLeft =
        PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput first →
      PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput rawRight =
        PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput second →
      ∀ {l r : Nat}
      (left : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram program) l)
      (right : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram program) r)
      (leftExpand rightExpand : Nat → Nat),
      GuardedHistory.RetainedEvents first left leftExpand →
      GuardedHistory.RetainedEvents second right rightExpand →
      (¬ Nonempty (GuardedHistory.ClosedEpisode left)) →
      (¬ Nonempty (GuardedHistory.ClosedEpisode right)) →
      PaperCordis.Progress.Quiet (left.state l) → PaperCordis.Progress.Quiet (right.state r) →
      ∀ leftPruned rightPruned,
      GuardedHistory.VestigeErasures (first.state leftLength) leftPruned →
      GuardedHistory.VestigeErasures (second.state rightLength) rightPruned →
      @PaperCordis.StageSimulation.Related A A (PaperCordis.TypedRegistry.Scalar ops) D _
        (PaperCordis.TypedCoeffectReplay.setoid observe) Eq leftPruned (left.state l) →
      @PaperCordis.StageSimulation.Related A A (PaperCordis.TypedRegistry.Scalar ops) D _
        (PaperCordis.TypedCoeffectReplay.setoid observe) Eq rightPruned (right.state r) →
      PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput left =
        PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput right) :
    RuntimeTableAgreement observe interpret leftRows rightRows := by
  obtain ⟨first, leftEvents, leftRelated, firstQuiet, leftBindings, leftInput⟩ :=
    interpreted_quiet_runtime_trace interpret rawLeft meaning leftQuiet callbacks leftRows
      leftRep leftFull leftVisible leftEndpoint
  obtain ⟨second, rightEvents, rightRelated, secondQuiet, rightBindings, rightInput⟩ :=
    interpreted_quiet_runtime_trace interpret rawRight meaning rightQuiet callbacks rightRows
      rightRep rightFull rightVisible rightEndpoint
  exact runtime_tables_after_episode_excision observe interpret first second leftBindings rightBindings
    firstQuiet secondQuiet stable recovery commutative respect
    (input first second leftEvents rightEvents
      (fun t bounded => (leftRelated t bounded).1) (fun t bounded => (rightRelated t bounded).1)
      leftInput rightInput)

/-- The raw and typed histories have the same closed episode intervals,
including the same actor and both boundaries. -/
theorem interpreted_closed_episode_iff
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D} {last : Nat}
    {interpret : ∀ key, D → Option (V key)}
    {raw : GuardedHistory.Trace rawProgram last}
    {typed : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram typedProgram) last}
    (related : ∀ t, t ≤ last → InterpretedRegistry interpret (raw.state t) (typed.state t))
    (name : A) (first final : Nat) :
    PaperCordis.Indexed.EpisodeAtOn raw.state last name first final ↔
      PaperCordis.Indexed.EpisodeAtOn typed.state last name first final := by
  have views (t : Nat) (bounded : t ≤ last) :=
    interpreted_registry_view (related t bounded) name
  constructor
  · intro interval
    obtain ⟨positive, ordered, bounded, installed, before, after⟩ := interval
    exact ⟨positive, ordered, bounded,
      fun t lower upper => (views t (by omega)) ▸ installed t lower upper,
      (views (first - 1) (by omega)) ▸ before, (views (final + 1) (by omega)) ▸ after⟩
  · intro interval
    obtain ⟨positive, ordered, bounded, installed, before, after⟩ := interval
    exact ⟨positive, ordered, bounded,
      fun t lower upper => (views t (by omega)).symm ▸ installed t lower upper,
      (views (first - 1) (by omega)).symm ▸ before, (views (final + 1) (by omega)).symm ▸ after⟩

theorem interpreted_open_history
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {typedProgram : D → PaperCordis.TypedRegistry.Instruction A ops D} {last : Nat}
    {interpret : ∀ key, D → Option (V key)}
    {raw : GuardedHistory.Trace rawProgram last}
    {typed : GuardedHistory.Trace (PaperCordis.TypedRegistry.encodeProgram typedProgram) last}
    (related : ∀ t, t ≤ last → InterpretedRegistry interpret (raw.state t) (typed.state t))
    (opened : ¬ Nonempty (GuardedHistory.ClosedEpisode raw)) :
    ¬ Nonempty (GuardedHistory.ClosedEpisode typed) := by
  rintro ⟨episode⟩
  exact opened ⟨⟨episode.name, episode.opened, episode.closed,
    (interpreted_closed_episode_iff related _ _ _).mpr episode.interval⟩⟩

/-- For histories with no closed episodes, compare runtime tables directly
from equality of the raw addressed command words. -/
theorem runtime_tables_of_open_guarded_histories
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {program : D → PaperCordis.TypedRegistry.Instruction A ops D}
    (observe : ∀ key, Setoid (V key)) (interpret : ∀ key, D → Option (V key))
    (meaning : ProgramInterpretation interpret rawProgram program)
    {leftLength rightLength : Nat}
    (rawLeft : GuardedHistory.Trace rawProgram leftLength)
    (rawRight : GuardedHistory.Trace rawProgram rightLength)
    (leftQuiet : PaperCordis.Progress.Quiet (rawLeft.state leftLength))
    (rightQuiet : PaperCordis.Progress.Quiet (rawRight.state rightLength))
    (callbacks : Callbacks α) (leftRows rightRows : Cordis.RealmSource.Rows α)
    (leftRep : Represents callbacks leftRows) (rightRep : Represents callbacks rightRows)
    (leftFull rightFull : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (leftVisible : Cordis.PaperAccumulator.normalize leftFull = decode callbacks leftRows)
    (rightVisible : Cordis.PaperAccumulator.normalize rightFull = decode callbacks rightRows)
    (leftEndpoint : rawLeft.state leftLength = registry leftFull)
    (rightEndpoint : rawRight.state rightLength = registry rightFull)
    (stable : PaperCordis.Repairs.GuardedLandingMatching.ChildContinuations (PaperCordis.TypedRegistry.encodeProgram program))
    (recovery : PaperCordis.PaperEffectEquations.ValueOperationWitness ops)
    (commutative : ∀ key, PaperCordis.PaperObservationEquations.CommutativeKey ops
      (PaperCordis.PartialCoeffectIndependenceContracts.tableSetoid observe (fun _ => True)) key)
    (respect : ∀ key, PaperCordis.PaperObservationEquations.OperationRespects ops key (observe key).r)
    (leftOpen : ¬ Nonempty (GuardedHistory.ClosedEpisode rawLeft))
    (rightOpen : ¬ Nonempty (GuardedHistory.ClosedEpisode rawRight))
    (input : PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput rawLeft =
      PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput rawRight) :
    RuntimeTableAgreement observe interpret leftRows rightRows := by
  obtain ⟨first, _, leftRelated, firstQuiet, leftBindings, leftInput⟩ :=
    interpreted_quiet_runtime_trace interpret rawLeft meaning leftQuiet callbacks leftRows
      leftRep leftFull leftVisible leftEndpoint
  obtain ⟨second, _, rightRelated, secondQuiet, rightBindings, rightInput⟩ :=
    interpreted_quiet_runtime_trace interpret rawRight meaning rightQuiet callbacks rightRows
      rightRep rightFull rightVisible rightEndpoint
  letI : Setoid (PaperCordis.TypedRegistry.Scalar ops) := PaperCordis.TypedCoeffectReplay.setoid observe
  have lawful := PaperCordis.TypedRegistry.encoded_program_callbacks ops observe program recovery commutative
  have firstSelf := first.self_related leftLength (Nat.le_refl _) lawful
  have secondSelf := second.self_related rightLength (Nat.le_refl _) lawful
  exact (runtime_tables_of_surviving_histories observe interpret leftBindings rightBindings first second
    (.refl _) (.refl _) firstSelf secondSelf stable
    (interpreted_open_history (fun t bounded => (leftRelated t bounded).1) leftOpen)
    (interpreted_open_history (fun t bounded => (rightRelated t bounded).1) rightOpen)
    firstQuiet secondQuiet (leftInput.symm.trans (input.trans rightInput)) recovery commutative respect).1

/-- The root-only premise can be checked on the implementation cut
before each accepted retirement or removal. -/
theorem guarded_root_only_iff_source_parents
    {paper : LivePaperProgram} {last : Nat} (trace : GuardedHistory.Trace paper last)
    (full : Nat → Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (cuts : ∀ cut, cut ≤ last → trace.state cut = registry (full cut)) :
    GuardedCanonicalSchedule.RootOnlyInput (GuardedBirthAddresses.orchestrationInput trace) ↔
      ∀ cut, cut < last → ∀ name,
        (trace.event cut = .command (.retire name) ∨ trace.event cut = .command (.remove name)) →
        ((full cut) name).any (fun row => row.parent.isNone) = true := by
  rw [GuardedCanonicalSchedule.root_only_input_iff_root_targets]
  apply forall_congr'
  intro cut
  apply forall_congr'
  intro bounded
  apply forall_congr'
  intro name
  apply forall_congr'
  intro command
  rw [cuts cut (Nat.le_of_lt bounded)]
  cases found : full cut name <;> simp [PaperCordis.Repairs.LegalHistory.rootAt, found, fiber]

/-- An implementation registry cut decides whether the next removal can
be advanced across the intervening lifecycle events in the guarded model. -/
theorem guarded_pull_source_removal_iff
    {paper : LivePaperProgram} {last : Nat} (trace : GuardedHistory.Trace paper last)
    (full : Nat → Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (cuts : ∀ cut, cut ≤ last → trace.state cut = registry (full cut))
    (opened : ¬ Nonempty (GuardedHistory.ClosedEpisode trace))
    (quiet : PaperCordis.Progress.Quiet (trace.state last))
    {start span : Nat} (bounded : start + span < last) {name : A}
    (callbacks : Callbacks α) (rows : Cordis.RealmSource.Rows α)
    (visible : Cordis.PaperAccumulator.normalize (full start) = decode callbacks rows)
    (removal : trace.event (start + span) = .command (.remove name))
    (block : ∀ cut, start ≤ cut → cut < start + span →
      ∃ kind actor, trace.event cut = .lifecycle kind actor) :
    decode callbacks rows name ≠ none ↔
      ∃ (moved : GuardedHistory.Trace paper last) (expand : Nat → Nat),
        PaperCordis.Repairs.GuardedCommandAlignment.CommandExchangePath trace moved expand ∧
        (∀ cut, cut ≤ start → moved.state cut = registry (full cut) ∧ moved.notes cut = trace.notes cut) ∧
        (∀ cut, cut < start → moved.event cut = trace.event cut) ∧
        moved.event start = .command (.remove name) ∧ moved.state (start + 1) name = none ∧
        GuardedBirthAddresses.commandAt moved start = GuardedBirthAddresses.commandAt trace (start + span) ∧
        GuardedBirthAddresses.orchestrationInput moved = GuardedBirthAddresses.orchestrationInput trace ∧
        (¬ Nonempty (GuardedHistory.ClosedEpisode moved)) ∧ PaperCordis.Progress.Quiet (moved.state last) := by
  have presence : trace.state start name ≠ none ↔ decode callbacks rows name ≠ none := by
    rw [cuts start (by omega), ← visible, ne_eq, registry_absent]
    simp [Cordis.PaperAccumulator.normalize]
  rw [← presence]
  rw [PaperCordis.Repairs.GuardedCommandAlignment.pull_removal_through_activations_iff
    trace opened quiet bounded removal block]
  constructor
  · rintro ⟨moved, expand, path, fixed, labels, event, vacant, addressed, input, openMoved, quietMoved⟩
    exact ⟨moved, expand, path, fun cut early =>
      ⟨(fixed cut early).1.trans (cuts cut (by omega)), (fixed cut early).2⟩,
      labels, event, vacant, addressed, input, openMoved, quietMoved⟩
  · rintro ⟨moved, expand, path, fixed, labels, event, vacant, addressed, input, openMoved, quietMoved⟩
    exact ⟨moved, expand, path, fun cut early =>
      ⟨(fixed cut early).1.trans (cuts cut (by omega)).symm, (fixed cut early).2⟩,
      labels, event, vacant, addressed, input, openMoved, quietMoved⟩

/-- Original root commands suffice for the source binding comparison
when all explicit commands target roots. Guarded unload and reuse are
allowed in either represented history. -/
theorem runtime_tables_of_root_only_guarded_histories
    {V : A → Type} {ops : PaperCordis.PaperEffectEquations.CoeffectOperations V}
    {rawProgram : LivePaperProgram}
    {program : D → PaperCordis.TypedRegistry.Instruction A ops D}
    (observe : ∀ key, Setoid (V key)) (interpret : ∀ key, D → Option (V key))
    (meaning : ProgramInterpretation interpret rawProgram program)
    {leftLength rightLength : Nat}
    (rawLeft : GuardedHistory.Trace rawProgram leftLength)
    (rawRight : GuardedHistory.Trace rawProgram rightLength)
    (leftQuiet : PaperCordis.Progress.Quiet (rawLeft.state leftLength))
    (rightQuiet : PaperCordis.Progress.Quiet (rawRight.state rightLength))
    (callbacks : Callbacks α) (leftRows rightRows : Cordis.RealmSource.Rows α)
    (leftRep : Represents callbacks leftRows) (rightRep : Represents callbacks rightRows)
    (leftFull rightFull : Cordis.Calculus.Registry A A D D (Cordis.Stages.Inverse A A D) D)
    (leftVisible : Cordis.PaperAccumulator.normalize leftFull = decode callbacks leftRows)
    (rightVisible : Cordis.PaperAccumulator.normalize rightFull = decode callbacks rightRows)
    (leftEndpoint : rawLeft.state leftLength = registry leftFull)
    (rightEndpoint : rawRight.state rightLength = registry rightFull)
    (stable : PaperCordis.Repairs.GuardedLandingMatching.ChildContinuations (PaperCordis.TypedRegistry.encodeProgram program))
    (recovery : PaperCordis.PaperEffectEquations.ValueOperationWitness ops)
    (commutative : ∀ key, PaperCordis.PaperObservationEquations.CommutativeKey ops
      (PaperCordis.PartialCoeffectIndependenceContracts.tableSetoid observe (fun _ => True)) key)
    (respect : ∀ key, PaperCordis.PaperObservationEquations.OperationRespects ops key (observe key).r)
    (leftRootOnly : PaperCordis.Repairs.GuardedCanonicalSchedule.RootOnlyInput
      (PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput rawLeft))
    (rightRootOnly : PaperCordis.Repairs.GuardedCanonicalSchedule.RootOnlyInput
      (PaperCordis.Repairs.GuardedBirthAddresses.orchestrationInput rawRight))
    (sameRoots : GuardedHistory.originalRoots rawLeft = GuardedHistory.originalRoots rawRight) :
    RuntimeTableAgreement observe interpret leftRows rightRows := by
  obtain ⟨first, _, _, firstQuiet, leftBindings, leftInput⟩ :=
    interpreted_quiet_runtime_trace interpret rawLeft meaning leftQuiet callbacks leftRows
      leftRep leftFull leftVisible leftEndpoint
  obtain ⟨second, _, _, secondQuiet, rightBindings, rightInput⟩ :=
    interpreted_quiet_runtime_trace interpret rawRight meaning rightQuiet callbacks rightRows
      rightRep rightFull rightVisible rightEndpoint
  have roots : GuardedHistory.originalRoots first = GuardedHistory.originalRoots second := by
    rw [GuardedCanonicalSchedule.originalRoots_of_input first, GuardedCanonicalSchedule.originalRoots_of_input second,
      ← leftInput, ← rightInput, ← GuardedCanonicalSchedule.originalRoots_of_input rawLeft,
      ← GuardedCanonicalSchedule.originalRoots_of_input rawRight]
    exact sameRoots
  have agreement := GuardedCanonicalSchedule.confluence_of_root_only_input first second firstQuiet secondQuiet
    (leftInput ▸ leftRootOnly) (rightInput ▸ rightRootOnly) roots stable observe recovery commutative respect
  exact typed_endpoint_agreement_to_runtime observe interpret leftRows rightRows (first.state leftLength)
    (second.state rightLength) leftBindings rightBindings agreement

private theorem inserted_is_root {model : Model} {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D} {world : World} {after : Snapshot α World}
    {events : List (Cordis.PaperLiveHistory.Label α)} {steps : List (RecordedStep α World)}
    (projected : ProjectedHistory model callbacks host fresh (.idle [] world) events steps after)
    (indexed : Indexed model (fun _ => none) steps.length)
    {cut : Nat} (within : cut < steps.length) (inserted : indexed.rule cut = .insert)
    (label : steps[cut].target = ⟨indexed.rule cut, indexed.actor cut⟩)
    (represented : Represents callbacks steps[cut].before.rows)
    (afterEq : decode callbacks steps[cut].after.rows = Cordis.PaperAccumulator.normalize (indexed.state (cut + 1))) :
    ∀ row, indexed.state (cut + 1) (indexed.actor cut) = some row → row.parent = none := by
  obtain ⟨_, ran, _, projects⟩ := projected.recorded_source steps[cut] (List.getElem_mem within)
  rw [label, inserted] at projects
  obtain ⟨declaration, source⟩ := source_of_insertion projects
  rw [source] at ran
  obtain ⟨_, _, installed⟩ := Cordis.PaperLiveRoot.insert_state callbacks _ _ _ declaration represented (accepted_insertion ran)
  intro row found
  have certificate := congrFun (afterEq.symm.trans installed) (indexed.actor cut)
  simp [Cordis.PaperAccumulator.normalize, found] at certificate
  exact congrArg Cordis.Calculus.Fiber.parent certificate

/-- Project the implementation's checked, accepted commits. Root-only
insertion comes from the recorded source events. The remaining admissions
concern the committed primitives and the active targets of saved retirement
records at actual unload indices. -/
theorem guarded_from_live_history {model : Model} {callbacks : Callbacks α}
    {host : Cordis.PaperStepExecution.Host α World} {fresh : D} {world : World} {after : Snapshot α World}
    {events : List (Cordis.PaperLiveHistory.Label α)}
    (meaning : Cordis.PaperLiveInterpretation.PreparedStages model callbacks host fresh)
    (respects : Cordis.PaperAccumulator.Respects model)
    (history : Live host fresh (.idle [] world) events after)
    (ordinary : ∀ event ∈ events, Ordinary event)
    (unload : UnloadCommitsAdmitted callbacks host fresh (.idle [] world) events)
    (paper : LivePaperProgram) (agrees : ProgramAgreement model.program paper) :
    ∃ (steps : List (RecordedStep α World)) (indexed : Indexed model (fun _ => none) steps.length),
      ProjectedHistory model callbacks host fresh (.idle [] world) events steps after ∧
      Cordis.PaperAccumulator.normalize (indexed.state steps.length) = decode callbacks after.rows ∧
      (∀ cut (_ : cut < steps.length),
        steps[cut].target = ⟨indexed.rule cut, indexed.actor cut⟩ ∧
        decode callbacks steps[cut].before.rows = Cordis.PaperAccumulator.normalize (indexed.state cut) ∧
        decode callbacks steps[cut].after.rows = Cordis.PaperAccumulator.normalize (indexed.state (cut + 1))) ∧
      ((∀ cut, cut < steps.length → CommittedHeadsSucceed model (indexed.rule cut) (indexed.actor cut)
          (indexed.state cut) (indexed.state (cut + 1))) →
        (∀ cut, cut < steps.length → indexed.rule cut = .unload →
          ∀ capture ∈ (sourceNotes indexed cut).2 (indexed.actor cut), ∀ child, capture.token = .retire child →
            (indexed.state cut child).map Cordis.Calculus.Fiber.retired = some false →
            (sourceNotes indexed cut).1 child = some capture.index) →
        ∃ guarded : PaperCordis.Repairs.GuardedHistory.Trace paper steps.length,
          (∀ cut, guarded.state cut = registry (indexed.state cut) ∧ guarded.notes cut = sourceNotes indexed cut) ∧
          (∀ cut, cut < steps.length → guarded.rule cut = ruleLabel (indexed.rule cut) ∧ guarded.actor cut = indexed.actor cut)) := by
  obtain ⟨_, _, _, _, _, _, _, steps, projected, indexed, endpoint, recorded⟩ :=
    Cordis.PaperLiveTrace.create_indexed_commits meaning respects history ordinary unload
  refine ⟨steps, indexed, projected, endpoint, ?_, ?_⟩
  · intro cut bounded
    obtain ⟨_, _, _, _, _, label, beforeEq, afterEq, _⟩ := recorded cut bounded
    exact ⟨label, beforeEq, afterEq⟩
  · intro successful identifies
    refine guarded_of_indexed indexed paper agrees ?_ successful ?_
    · intro cut bounded inserted
      obtain ⟨_, _, _, represented, _, label, _, afterEq, _⟩ := recorded cut bounded
      exact inserted_is_root projected indexed bounded inserted label represented afterEq
    · intro cut bounded unloading notesAgree
      exact cleanup_of_live_captures _ _ _ notesAgree (identifies cut bounded unloading)

end CheckedHistory

end CordisImplementationBridge

run_cmd PaperCordis.AxiomAudit.check `CordisImplementationBridge
