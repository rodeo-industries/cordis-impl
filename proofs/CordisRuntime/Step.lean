import CordisRuntime.Model

/-! An executable decision procedure for the runtime's ordinary transitions. -/
namespace CordisRuntime

open Cordis
open Cordis.Calculus (Phase Target Relied Insertable Removable)

def allRows (rows : Rows) (p : Id → Row → Bool) : Bool :=
  rows.all fun pair => ((rows.get pair.1).map (p pair.1)).getD true

theorem allRows_iff (rows : Rows) (p : Id → Row → Bool) :
    allRows rows p = true ↔ ∀ name row, rows.get name = some row → p name row = true := by
  constructor
  · intro checked name row found
    exact Entries.all_get rows p checked found
  · intro atRow
    apply List.all_eq_true.mpr
    intro pair _
    cases found : rows.get pair.1 <;> simp [found, atRow]

def insertable (rows : Rows) (name : Id) (decl : Declaration) (parent : Option Id) : Bool :=
  (rows.get name).isNone && (parent.map fun p => (rows.get p).isSome).getD true &&
    allRows rows (fun _ row => decl.provides.all fun key => !row.declaration.provides.contains key)

def removable (rows : Rows) (actor : Id) (row : Row) : Bool :=
  row.retired && (decide (row.status = .inactive)) && row.table.isEmpty &&
    allRows rows (fun _ child => decide (child.parent ≠ some actor))

def offer (rows : Rows) (key provider : Id) : Bool :=
  ((rows.get provider).map fun row => row.status.isActive && (row.table.get key).isSome).getD false

def target (rows : Rows) (actor : Id) (row : Row) (view : Entries Id) : Bool :=
  !row.retired && row.declaration.requires.all fun key => offer rows key (viewOf actor view key)

def unrelied (rows : Rows) (actor : Id) : Bool :=
  allRows rows fun consumer row =>
    consumer == actor || ((row.status.view.map fun view =>
      row.declaration.requires.all fun key => viewOf consumer view key != actor).getD true)

theorem insertable_spec (rows : Rows) (name : Id) (decl : Declaration) (parent : Option Id) :
    insertable rows name decl parent = true ↔ Insertable (registry rows) name decl.spec parent := by
  unfold insertable Insertable
  simp only [Bool.and_eq_true, registry, Option.isNone_iff_eq_none, Option.map_eq_none_iff, allRows_iff]
  have parents : (parent.map fun p => (rows.get p).isSome).getD true = true ↔
      ∀ p, parent = some p → rows.get p ≠ none := by
    cases parent <;> simp [Option.isSome_iff_ne_none]
  simp only [parents, and_assoc, ne_eq, Option.map_eq_none_iff]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro safe other key
    cases found : rows.get other with
    | none => trivial
    | some row =>
      intro demand
      have member : key ∈ decl.provides := List.contains_iff_mem.mp demand
      simpa [found, Row.spec, Declaration.spec] using List.all_eq_true.mp (safe other row found) key member
  · intro safe other row found
    apply List.all_eq_true.mpr
    intro key member
    have h := safe other key
    simp only [found, Option.map_some, Row.spec, Declaration.spec] at h
    simpa using h (List.contains_iff_mem.mpr member)

theorem removable_sound (rows : Rows) (actor : Id) (row : Row) (found : rows.get actor = some row)
    (allowed : removable rows actor row = true) : Removable (registry rows) actor := by
  simp only [removable, Bool.and_eq_true, decide_eq_true_eq, allRows_iff] at allowed
  obtain ⟨⟨⟨retired, idle⟩, empty⟩, noChildren⟩ := allowed
  have table : row.table = [] := List.isEmpty_iff.mp empty
  have emptyTable (key : Id) : row.table.get key = none := by rw [table]; rfl
  simp only [Removable, registry, found, Option.map_some, Row.spec, retired, idle, Status.spec,
    emptyTable, Option.map_none, true_and]
  refine ⟨fun _ => trivial, ?_⟩
  intro child
  cases here : rows.get child with
  | none => trivial
  | some entry => exact noChildren child entry here

theorem offer_spec (rows : Rows) (key provider : Id) :
    offer rows key provider = true ↔ match registry rows provider with
      | none => False
      | some row => row.phase.available ∧ row.table key ≠ none := by
  cases found : rows.get provider with
  | none => simp [offer, registry, found]
  | some row =>
    cases status : row.status <;> simp [offer, registry, found, Row.spec, Status.spec, Status.isActive,
      status, Phase.available, Option.isSome_iff_ne_none]

theorem target_spec (rows : Rows) (actor : Id) (row : Row) (view : Entries Id)
    (found : rows.get actor = some row) :
    target rows actor row view = true ↔ Target (registry rows) actor (viewOf actor view) := by
  simp only [target, Bool.and_eq_true, Bool.not_eq_true', Target, registry, found, Option.map_some,
    Row.spec, Declaration.spec]
  apply and_congr_right
  intro _
  constructor
  · intro ready key needed
    have offered := (offer_spec rows key _).mp (List.all_eq_true.mp ready key (List.contains_iff_mem.mp needed))
    cases here : rows.get (viewOf actor view key)
    · simp [registry, here] at offered
    · simpa [registry, here] using offered
  · intro ready
    apply List.all_eq_true.mpr
    intro key member
    apply (offer_spec rows key _).mpr
    have offered := ready key (List.contains_iff_mem.mpr member)
    cases here : rows.get (viewOf actor view key)
    · simp [here] at offered
    · simpa [registry, here] using offered

theorem unrelied_sound (rows : Rows) (actor : Id) (ready : unrelied rows actor = true) :
    ¬ Relied (registry rows) actor := by
  rintro ⟨name, different, relies⟩
  cases found : rows.get name with
  | none => simp [registry, found] at relies
  | some row =>
    have test := (allRows_iff ..).mp ready name row found
    simp only [beq_eq_false_iff_ne.mpr different, Bool.false_or] at test
    cases status : row.status with
    | inactive => simp [registry, found, Row.spec, status, Status.spec, Phase.committed] at relies
    | reloading code stack view | active stack view | unloading stack view =>
      obtain ⟨key, needed, same⟩ : ∃ key, row.declaration.requires.contains key ∧
          viewOf name view key = actor := by
        simpa only [registry, found, Option.map_some, Row.spec, status, Status.spec, Phase.committed,
          Declaration.spec] using relies
      have noMatch : ∀ k ∈ row.declaration.requires, viewOf name view k ≠ actor := by
        simpa [status, Status.view] using test
      exact noMatch key (List.contains_iff_mem.mp needed) same

def ownerOf (rows : Rows) (actor key : Id) : Option Id := do
  let row ← rows.get actor
  if row.declaration.provides.contains key then some actor
  else if row.declaration.requires.contains key then row.status.view.map (fun view => viewOf actor view key)
  else none

def location (rows : Rows) (actor key : Id) : Option (Id × Value) := do
  let owner ← ownerOf rows actor key
  let value ← binding rows owner key
  pure (owner, value)

theorem location_spec (rows : Rows) (actor key : Id) :
    Stages.location (registry rows) actor key = (location rows actor key).map (fun (n, v) => (n, pack key v)) := by
  have owner : Stages.bindingOwner (registry rows) actor key = ownerOf rows actor key := by
    cases found : rows.get actor with
    | none => simp [Stages.bindingOwner, ownerOf, registry, found]
    | some row =>
      cases h : row.status <;> simp [Stages.bindingOwner, ownerOf, registry, found, Row.spec, Declaration.spec,
        Status.spec, Status.view, Phase.committed, h]
  rw [Stages.location, owner]
  cases found : ownerOf rows actor key with
  | none => simp [location, found]
  | some name => cases row : rows.get name with
    | none => simp [location, found, binding, registry, row]
    | some provider =>
      cases value : provider.table.get key <;>
        simp [location, found, binding, registry, row, value, Row.spec]

structure Landing where
  rows : Rows
  token : Token
  next : Option Code

def land (rows : Rows) (stamp : Nat) (actor : Id) (code : Code) (draw : Option Id) : Option Landing :=
  match code with
  | .done => some ⟨rows, .unit, none⟩
  | .unit tail => some ⟨rows, .unit, tail.continuation⟩
  | .provide key value tail => do
    let row ← rows.get actor
    if row.declaration.provides.contains key && (row.table.get key).isNone then
      pure ⟨write rows actor key (some value), .restrict actor key, tail.continuation⟩
    else none
  | .operate key delta tail => do
    let (owner, value) ← location rows actor key
    let out ← shift delta value
    pure ⟨write rows owner key (some out), .operate owner key delta, tail.continuation⟩
  | .instantiate requires provides entry tail => do
    let child ← draw
    let decl : Declaration := ⟨requires, provides, entry⟩
    if insertable rows child decl (some actor) then
      pure ⟨rows.set child (some (Row.fresh decl (some actor) stamp)), .retire child, tail.continuation⟩
    else none

theorem land_sound (rows : Rows) (stamp : Nat) (actor : Id) (code : Code) (draw : Option Id)
    (out : Landing) (accepted : land rows stamp actor code draw = some out) :
    Stages.Land program actor code (registry rows) (registry out.rows) out.token.spec out.next := by
  cases code with
  | done =>
    simp [land] at accepted
    subst out
    exact .unit _ _ _ rfl
  | unit tail =>
    simp [land] at accepted
    subst out
    exact .unit _ _ _ rfl
  | provide key value tail =>
    cases found : rows.get actor with
    | none => simp [land, found] at accepted
    | some row =>
      simp only [land, found, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at accepted
      split at accepted
      · rename_i ready
        cases accepted
        simp only [Bool.and_eq_true] at ready
        rw [registry_write]
        exact .provide _ _ _ (row.spec actor) key (pack key value) rfl
          (by simp [registry, found]) ready.1 (by simp [Row.spec, Option.isNone_iff_eq_none.mp ready.2])
      · contradiction
  | operate key delta tail =>
    cases located : location rows actor key with
    | none => simp [land, located] at accepted
    | some pair =>
      obtain ⟨owner, input⟩ := pair
      cases shifted : shift delta input with
      | none => simp [land, located, shifted] at accepted
      | some value =>
        simp [land, located, shifted] at accepted
        subst out
        rw [registry_write]
        exact .operate _ _ _ key (TypedRegistry.encodeOperation ops key () delta) owner (pack key input)
          (pack key value) (TypedCoeffectReplay.encodeMap key (shift (-delta)))
          (TypedRegistry.packOutcome ops key () ()) rfl
          (by simp [location_spec, located]) (by simp [TypedRegistry.encodeOperation, ops, shifted])
  | instantiate requires provides entry tail =>
    cases draw with
    | none => simp [land] at accepted
    | some child =>
      simp only [land, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at accepted
      split at accepted
      · rename_i ready
        cases accepted
        rw [registry_insert]
        exact .instantiate _ _ _ _ child rfl ((insertable_spec ..).mp ready)
      · contradiction

def applyInverse (births : Id → Option Nat) (rows : Rows) (saved : Saved) : Option Rows :=
  match saved.token with
  | .unit => some rows
  | .restrict owner key => some (write rows owner key none)
  | .operate owner key delta => do
    let value ← binding rows owner key
    let restored ← shift (-delta) value
    pure (write rows owner key (some restored))
  | .retire child => some (if births child = some saved.stamp then retire rows child else rows)

theorem applyInverse_sound (births : Id → Option Nat) (rows : Rows) (saved : Saved) (out : Rows)
    (accepted : applyInverse births rows saved = some out) :
    registry out = saved.spec.apply births (registry rows) := by
  obtain ⟨token, stamp⟩ := saved
  cases token with
  | unit => simp [applyInverse, Saved.spec, Token.spec, Repairs.IncarnationReplay.Capture.apply, Stages.undo] at accepted ⊢
            subst out; rfl
  | restrict owner key =>
    simp [applyInverse] at accepted
    subst out
    exact registry_write rows owner key none
  | operate owner key delta =>
    cases found : rows.get owner with
    | none => simp [applyInverse, binding, found] at accepted
    | some row =>
      cases bound : row.table.get key with
      | none => simp [applyInverse, binding, found, bound] at accepted
      | some val =>
        cases calls : shift (-delta) val with
        | none => simp [applyInverse, binding, found, bound, calls] at accepted
        | some restored =>
          simp [applyInverse, binding, found, bound, calls] at accepted
          subst out
          rw [registry_write]
          change Stages.write _ _ _ _ = Stages.undo (.operate owner key _) _
          funext other
          by_cases same : other = owner
          · subst other
            simp only [Stages.write, Stages.undo, Calculus.modify_self, registry, found, Option.map_some]
            congr 2
            funext query
            by_cases atKey : query = key
            · subst query
              simp [Row.spec, bound, calls]
            · simp [atKey]
          · simp [Stages.write, Stages.undo, Calculus.modify, same]
  | retire child =>
    simp only [applyInverse, Option.some.injEq] at accepted
    subst out
    by_cases h : births child = some stamp <;>
      simp [h, Saved.spec, Token.spec, Repairs.IncarnationReplay.Capture.apply]

def discharge (births : Id → Option Nat) (rows : Rows) (word : List Saved) : Option Rows :=
  match word with
  | [] => some rows
  | head :: tail => (applyInverse births rows head).bind fun mid => discharge births mid tail

theorem discharge_sound (births : Id → Option Nat) (rows : Rows) (word : List Saved) (out : Rows)
    (accepted : discharge births rows word = some out) :
    registry out = Repairs.IncarnationReplay.replay births (word.map Saved.spec) (registry rows) := by
  induction word generalizing rows with
  | nil => simp [discharge] at accepted; subst out; rfl
  | cons head tail ih =>
    obtain ⟨mid, executed, remaining⟩ := Option.bind_eq_some_iff.mp accepted
    simp only [List.map_cons, Repairs.IncarnationReplay.replay, ← applyInverse_sound _ _ _ _ executed]
    exact ih mid remaining

inductive Request where
  | insert (actor : Id) (declaration : Declaration)
  | retire (actor : Id) (birth : Nat)
  | remove (actor : Id) (birth : Nat)
  | begin (actor : Id) (view : Entries Id)
  | advance (actor : Id) (draw : Option Id) (abort : Bool)
  | leave (actor : Id)
  | unload (actor : Id)
  deriving Repr

def advance (rows : Rows) (stamp : Nat) (actor : Id) (row : Row) (draw : Option Id) (abort : Bool) :
    Option (Event × Rows) := do
  let .reloading code stack view := row.status | none
  if abort then
    if target rows actor row view then none
    else pure (.lifecycle .divert actor, mark rows actor (.unloading stack view))
  else
    let out ← land rows stamp actor code draw
    let saved := ⟨out.token, stamp⟩ :: stack
    if target rows actor row view then
      match out.next with
      | none => pure (.lifecycle .finish actor, mark out.rows actor (.active saved view))
      | some next => pure (.lifecycle .iter actor, mark out.rows actor (.reloading next saved view))
    else pure (.lifecycle .divert actor, mark out.rows actor (.unloading saved view))

def execute (rows : Rows) (stamp : Nat) (request : Request) : Option (Event × Rows) :=
  match request with
  | .insert actor decl =>
    if insertable rows actor decl none then
      some (.command (.insert actor decl.spec), rows.set actor (some (Row.fresh decl none stamp)))
    else none
  | .retire actor birth => do
    let row ← rows.get actor
    if row.birth = birth then pure (.command (.retire actor), retire rows actor)
    else none
  | .remove actor birth => do
    let row ← rows.get actor
    if row.birth = birth ∧ removable rows actor row then
      pure (.command (.remove actor), rows.set actor none)
    else none
  | .begin actor view => do
    let row ← rows.get actor
    if row.status = .inactive ∧ target rows actor row view then
      pure (.lifecycle .begin actor, mark rows actor (.reloading row.declaration.entry [] view))
    else none
  | .advance actor draw abort => (rows.get actor).bind fun row => advance rows stamp actor row draw abort
  | .leave actor => do
    let row ← rows.get actor
    let .active stack view := row.status | none
    if target rows actor row view then none
    else pure (.lifecycle .leave actor, mark rows actor (.unloading stack view))
  | .unload actor => do
    let row ← rows.get actor
    let .unloading stack _ := row.status | none
    if unrelied rows actor then
      let cleaned ← discharge (live rows) rows stack
      pure (.lifecycle .unload actor, mark cleaned actor .inactive)
    else none

end CordisRuntime
