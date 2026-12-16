import Cordis.Repairs.GuardedHistory
import Cordis.TypedProgram

/-! Concrete finite data and its interpretation in the guarded Cordis calculus. -/
namespace CordisRuntime

open Cordis
open Cordis.Calculus (Component Phase Fiber Registry View)
open Cordis.Repairs.IncarnationReplay (Capture)

abbrev Id := String
abbrev Entries (α : Type) := List (Id × α)

namespace Entries

variable {α : Type}

def get (entries : Entries α) (key : Id) : Option α := entries.lookup key

def set (entries : Entries α) (key : Id) (value : Option α) : Entries α :=
  let rest := entries.filter fun entry => entry.1 != key
  match value with
  | none => rest
  | some entry => (key, entry) :: rest

private theorem lookup_cons (query name : Id) (entry : α) (rest : Entries α) :
    ((name, entry) :: rest).lookup query = if query = name then some entry else rest.lookup query := by
  by_cases same : query = name
  · simp [same]
  · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr same, same]

@[simp] theorem get_set (entries : Entries α) (key query : Id) (value : Option α) :
    (set entries key value).get query = if query = key then value else entries.get query := by
  have drop : ∀ entries : Entries α,
      (List.filter (fun (entry : Id × α) => entry.1 != key) entries).lookup query =
        if query = key then none else entries.lookup query := by
    intro entries
    induction entries with
    | nil => split <;> rfl
    | cons head tail ih =>
      obtain ⟨name, entry⟩ := head
      by_cases same : name = key
      · subst name
        simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, if_false, lookup_cons, ih]
        split <;> rfl
      · have keep : (name != key) = true := bne_iff_ne.mpr same
        simp only [List.filter_cons, keep, if_true, lookup_cons, ih]
        by_cases equal : query = key
        · subst query; simp only [Ne.symm same, if_false, if_true]
        · simp only [equal, if_false]
  cases value <;> simp [set, get, drop, lookup_cons]
  split <;> rfl

theorem all_get (entries : Entries α) (p : Id → α → Bool)
    (test : (entries.all fun pair => ((entries.get pair.1).map (p pair.1)).getD true) = true)
    {key : Id} {value : α} (found : entries.get key = some value) : p key value = true := by
  have present : (entries.lookup key).isSome = true := by
    change (entries.get key).isSome = true
    simp [found]
  obtain ⟨entry, member, equal⟩ := List.lookup_isSome_iff.mp present
  simpa [← beq_iff_eq.mp equal, found] using List.all_eq_true.mp test entry member

end Entries

/-- Opaque literals carry data. The only native coeffect translates integers. -/
inductive Value where
  | integer (value : Int)
  | literal (value : String)
  deriving DecidableEq, Repr

def shift (delta : Int) : Value → Option Value
  | .integer value => some (.integer (value + delta))
  | .literal _ => none

def ops : PaperEffectEquations.CoeffectOperations (fun _ : Id => Value) where
  Name _ := Unit
  Argument _ _ := Int
  Outcome _ _ := Unit
  operation _ _ delta := ⟨fun input => (shift delta input).map fun out => (out, shift (-delta), ())⟩

abbrev Scalar := TypedRegistry.Scalar ops

/-- A finite staged program. A component can be supplied with any insertion;
its actual stage code is part of the component's immutable declaration. -/
inductive Code where
  | done
  | unit (rest : Code)
  | provide (key : Id) (value : Value) (rest : Code)
  | operate (key : Id) (delta : Int) (rest : Code)
  | instantiate (requires provides : List Id) (entry rest : Code)
  deriving DecidableEq, Repr

def Code.continuation : Code → Option Code
  | .done => none
  | code => some code

structure Declaration where
  requires : List Id
  provides : List Id
  entry : Code
  deriving DecidableEq, Repr

def Declaration.spec (c : Declaration) : Component Id Code :=
  ⟨c.requires.contains, c.provides.contains, c.entry⟩

def typedProgram : Code → TypedRegistry.Instruction Id ops Code
  | .done => ⟨.unit, fun _ => none⟩
  | .unit rest => ⟨.unit, fun _ => rest.continuation⟩
  | .provide key value rest => ⟨.provide key value, fun _ => rest.continuation⟩
  | .operate key delta rest => ⟨.operate key () delta, fun _ => rest.continuation⟩
  | .instantiate requires provides entry rest =>
    ⟨.instantiate (Declaration.spec ⟨requires, provides, entry⟩), fun _ => rest.continuation⟩

abbrev program := TypedRegistry.encodeProgram typedProgram
abbrev Undo := Stages.Inverse Id Id Scalar
abbrev R := Registry Id Id Scalar Code Undo Unit
abbrev F := Fiber Id Id Scalar Code Undo Unit
abbrev Notes := Cordis.Repairs.Vestigial.CutNotes Id Id Scalar
abbrev Event := Cordis.Repairs.LegalHistory.Event Id Id Code
abbrev pack (key : Id) (value : Value) : Scalar := TypedCoeffectReplay.pack key value

inductive Token where
  | unit
  | restrict (owner key : Id)
  | operate (owner key : Id) (delta : Int)
  | retire (child : Id)
  deriving DecidableEq, Repr

def Token.spec : Token → Undo
  | .unit => .unit
  | .restrict owner key => .restrict owner key
  | .operate owner key delta => .operate owner key (TypedCoeffectReplay.encodeMap key (shift (-delta)))
  | .retire child => .retire child

structure Saved where
  token : Token
  stamp : Nat
  deriving DecidableEq, Repr

def Saved.spec (entry : Saved) : Capture Id Id Scalar := ⟨entry.token.spec, entry.stamp⟩

def viewOf (actor : Id) (providers : Entries Id) : View Id Id :=
  fun key => (providers.get key).getD actor

inductive Status where
  | inactive
  | reloading (code : Code) (saved : List Saved) (view : Entries Id)
  | active (saved : List Saved) (view : Entries Id)
  | unloading (saved : List Saved) (view : Entries Id)
  deriving DecidableEq, Repr

def Status.spec (actor : Id) : Status → Phase Id Id Code Undo
  | .inactive => .inactive
  | .reloading code saved view => .reloading code (saved.map fun x => x.token.spec) (viewOf actor view)
  | .active saved view => .active (saved.map fun x => x.token.spec) (viewOf actor view)
  | .unloading saved view => .unloading (saved.map fun x => x.token.spec) (viewOf actor view)

def Status.saved : Status → List Saved
  | .inactive => []
  | .reloading _ saved _ | .active saved _ | .unloading saved _ => saved

def Status.view : Status → Option (Entries Id)
  | .inactive => none
  | .reloading _ _ view | .active _ view | .unloading _ view => some view

def Status.isActive : Status → Bool
  | .active .. => true
  | _ => false

structure Row where
  declaration : Declaration
  parent : Option Id
  table : Entries Value
  retired : Bool
  status : Status
  birth : Nat
  deriving DecidableEq, Repr

def Row.spec (actor : Id) (row : Row) : F :=
  ⟨row.declaration.spec, row.parent, fun key => (row.table.get key).map (pack key),
    row.retired, row.status.spec actor⟩

def Row.fresh (declaration : Declaration) (parent : Option Id) (birth : Nat) : Row :=
  ⟨declaration, parent, [], false, .inactive, birth⟩

abbrev Rows := Entries Row

def registry (rows : Rows) : R := fun name => (rows.get name).map (Row.spec name)

def live (rows : Rows) : Id → Option Nat := fun name => (rows.get name).map Row.birth

def savedAt (rows : Rows) (name : Id) : List Saved :=
  ((rows.get name).map fun row => row.status.saved).getD []

def notes (rows : Rows) : Notes := (live rows, fun name => (savedAt rows name).map Saved.spec)

def binding (rows : Rows) (owner key : Id) : Option Value :=
  (rows.get owner).bind fun row => row.table.get key

def edit (rows : Rows) (actor : Id) (change : Row → Row) : Rows :=
  match rows.get actor with
  | none => rows
  | some row => rows.set actor (some (change row))

@[simp] theorem get_edit (rows : Rows) (actor query : Id) (change : Row → Row) :
    (edit rows actor change).get query =
      if query = actor then (rows.get query).map change else rows.get query := by
  by_cases equal : query = actor
  · subst query
    cases present : rows.get actor <;> simp [edit, present]
  · cases present : rows.get actor <;> simp [edit, present, equal]

def mark (rows : Rows) (actor : Id) (status : Status) : Rows :=
  edit rows actor fun row => { row with status := status }

def retire (rows : Rows) (actor : Id) : Rows :=
  edit rows actor fun row => { row with retired := true }

def write (rows : Rows) (owner key : Id) (value : Option Value) : Rows :=
  edit rows owner fun row => { row with table := row.table.set key value }

@[simp] theorem registry_set (rows : Rows) (actor : Id) (value : Option Row) :
    registry (rows.set actor value) actor = value.map (Row.spec actor) := by simp [registry]

theorem registry_insert (rows : Rows) (actor : Id) (decl : Declaration) (parent : Option Id) (stamp : Nat) :
    registry (rows.set actor (some (Row.fresh decl parent stamp))) =
      Calculus.put (registry rows) actor (Calculus.fresh decl.spec parent) := by
  funext name
  by_cases same : name = actor <;> simp [registry, Calculus.put, same]
  rfl

theorem registry_erase (rows : Rows) (actor : Id) :
    registry (rows.set actor none) = Calculus.erase (registry rows) actor := by
  funext name
  simp [registry, Calculus.erase]
  split <;> rfl

private theorem registry_edit (rows : Rows) (actor : Id) (change : Row → Row) (f : F → F)
    (related : ∀ row, (change row).spec actor = f (row.spec actor)) :
    registry (edit rows actor change) = Calculus.modify (registry rows) actor f := by
  funext name
  by_cases same : name = actor
  · subst name
    cases present : rows.get actor <;> simp [registry, Calculus.modify, present, related]
  · simp [registry, Calculus.modify, same]

@[simp] theorem registry_mark (rows : Rows) (actor : Id) (status : Status) :
    registry (mark rows actor status) = Calculus.mark (registry rows) actor (status.spec actor) :=
  registry_edit _ _ _ _ fun _ => rfl

@[simp] theorem registry_retire (rows : Rows) (actor : Id) :
    registry (retire rows actor) = Calculus.retire (registry rows) actor :=
  registry_edit _ _ _ _ fun _ => rfl

@[simp] theorem registry_write (rows : Rows) (owner key : Id) (value : Option Value) :
    registry (write rows owner key value) = Stages.write (registry rows) owner key (value.map (pack key)) := by
  apply registry_edit
  intro row
  simp only [Row.spec]
  congr 1
  funext query
  by_cases same : query = key <;> simp [same]

theorem saved_projects (rows : Rows) (name : Id) :
    ((savedAt rows name).map Saved.spec).map Capture.token = PartialReplayRegistry.saved (registry rows) name := by
  cases present : rows.get name with
  | none => simp [savedAt, PartialReplayRegistry.saved, registry, present]
  | some row =>
    cases h : row.status <;>
      simp [savedAt, PartialReplayRegistry.saved, registry, present, Row.spec, h,
        Status.spec, Status.saved, Phase.accumulator, Saved.spec, Function.comp_def]

end CordisRuntime
