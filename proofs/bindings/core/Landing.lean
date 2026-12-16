import Captures

namespace CordisClojure
open Cordis Cordis.Repairs
variable {V : Type}

def owner (s : Rows V) (a k : Id) : Option Id := do
  let row ← s a
  if row.component.provides k then some a
  else if row.component.requires k then row.phase.committed.map (· k)
  else none

def location (s : Rows V) (a k : Id) : Option (Id × V) := do
  let b ← owner s a k
  let row ← s b
  let value ← row.table k
  return (b, value)

theorem owner_spec (s : Rows V) (a k : Id) : owner s a k = Stages.bindingOwner (registry s) a k := by
  cases h : s a <;> simp [owner, Stages.bindingOwner, registry, h, Row.bare]

theorem location_spec (s : Rows V) (a k : Id) : location s a k = Stages.location (registry s) a k := by
  unfold location Stages.location
  rw [← owner_spec]
  cases owner s a k with
  | none => rfl
  | some b =>
    cases h : s b with
    | none => simp [registry, h]
    | some row => cases v : row.table k <;> simp [registry, h, Row.bare, v]

structure Hit (V : Type) where
  state : State V
  undo : Token V
  next : Option Id

def Hit.rows (h : Hit V) : Rows V := h.state.rows

/-- A landing shaped like the four primitive return vectors in the kernel. -/
inductive Landing (p : Program V) (s : State V) (a pc : Id) (stamp : Nat) (draw : Option Id) : Hit V → Prop
  | unit (action : (p pc).action = .unit) :
      Landing p s a pc stamp draw ⟨s, .unit, (p pc).next .unit⟩
  | provide (r : Row V) (k : Id) (x : V) (action : (p pc).action = .provide k x)
      (found : s.rows a = some r) (permit : r.component.provides k = true) (vacant : r.table k = none) :
      Landing p s a pc stamp draw ⟨writeState s a k (some x), .restrict a k, (p pc).next (.value x)⟩
  | operate (k : Id) (run) (b : Id) (old new : V) (inv : V → V) (outcome : V)
      (action : (p pc).action = .operate k run) (located : location s.rows a k = some (b, old))
      (ok : run old = .ok (new, inv, outcome)) :
      Landing p s a pc stamp draw ⟨writeState s b k (some new), .operate b k inv, (p pc).next (.value outcome)⟩
  | instantiate (d : Decl) (child : Id) (action : (p pc).action = .instantiate d)
      (chosen : draw = some child) (parent : s.rows a ≠ none) (room : insertable s.rows child d) :
      Landing p s a pc stamp draw ⟨plantState s child d (some a) stamp, .retire child, (p pc).next (.child child)⟩

theorem Landing.native {p : Program V} {s a pc stamp draw hit} (h : Landing p s a pc stamp draw hit) :
    Stages.Land p a pc (registry s.rows) (registry hit.rows) hit.undo hit.next := by
  cases h with
  | unit action => exact .unit _ _ _ action
  | provide r k x action found permit vacant =>
    simpa only [Hit.rows, writeState, registry_write] using
      (Stages.Execution.provide (result := fun c => (p c).next) _ _ _ r.bare _ _ action (registry_at found) permit vacant)
  | operate k run b old new inv outcome action located ok =>
    rw [location_spec] at located
    simpa only [Hit.rows, writeState, registry_write] using
      (Stages.Execution.operate (result := fun c => (p c).next) _ _ _ _ _ _ _ _ _ _ action located ok)
  | instantiate d child action _ parent room =>
    have ready := insertable_spec room (p := some a) (by intro b eq; cases eq; exact parent)
    simpa only [Hit.rows, plantState, registry_plant] using
      (Stages.Execution.instantiate (result := fun c => (p c).next) _ _ _ _ _ action ready)

theorem present_of_birth {s t : Rows V} {a} (same : birth t = birth s) (old : s a ≠ none) : t a ≠ none := by
  intro absent
  apply old
  exact (birth_none s a).mp ((congrFun same a).symm.trans ((birth_none t a).mpr absent))

theorem Landing.books {p : Program V} {s a pc n draw hit} (h : Landing p s a pc n draw hit) (old : s.rows a ≠ none) :
    BirthUpdate s.rows hit.rows n ∧ stackAt hit.rows = stackAt s.rows ∧ hit.rows a ≠ none := by
  cases h with
  | unit => exact ⟨same_birth_update rfl _, rfl, old⟩
  | provide => exact ⟨same_birth_update (birth_write ..) _, stack_write .., present_of_birth (birth_write ..) old⟩
  | operate => exact ⟨same_birth_update (birth_write ..) _, stack_write .., present_of_birth (birth_write ..) old⟩
  | instantiate d child _ _ _ room =>
    refine ⟨plant_birth_update room.1 d (some a) n, stack_plant _ room.1 d (some a) n, ?_⟩
    have ne : a ≠ child := fun eq => old (eq ▸ room.1)
    simpa [Hit.rows, plantState, plant, setAt, ne] using old

theorem Landing.wellIndexed {p : Program V} {s a pc n draw hit} (wi : WellIndexed s)
    (h : Landing p s a pc n draw hit) : WellIndexed hit.state := by
  cases h with
  | unit => exact wi
  | provide => exact wellIndexed_write wi _ _ _
  | operate => exact wellIndexed_write wi _ _ _
  | instantiate d child _ _ _ room => exact wellIndexed_plant wi room (some a) n

theorem Landing.row_phase {p : Program V} {s a pc n draw hit} {row : Row V}
    (found : s.rows a = some row) (h : Landing p s a pc n draw hit) :
    ∃ row', hit.state.rows a = some row' ∧ row'.phase.committed = row.phase.committed := by
  cases h with
  | unit => exact ⟨row, found, rfl⟩
  | provide _ k x _ _ _ _ => exact ⟨{ row with table := setAt row.table k (some x) }, by simp [writeState, write, edit, setAt, found], rfl⟩
  | operate k _ b _ new _ _ _ _ _ =>
    by_cases eq : b = a
    · subst eq; exact ⟨{ row with table := setAt row.table k (some new) }, by simp [writeState, write, edit, setAt, found], rfl⟩
    · exact ⟨row, by simp [writeState, write, edit, setAt, Ne.symm eq, found], rfl⟩
  | instantiate d child _ _ _ room =>
    have ne : a ≠ child := fun eq => by rw [eq] at found; rw [room.1] at found; cases found
    exact ⟨row, by simp [plantState, plant, setAt, ne, found], rfl⟩

inductive Command where
  | insert (a : Id) (d : Decl) | retire (a : Id) | remove (a : Id)
  | begin (a : Id) (v : View)
  | iter (a : Id) (draw : Option Id) | finish (a : Id) (draw : Option Id)
  | divert (a : Id) | divertLand (a : Id) (draw : Option Id) | leave (a : Id) | unload (a : Id)

def Command.event : Command → LegalHistory.Event Id Id Id
  | .insert a d => .command (.insert a d)
  | .retire a => .command (.retire a)
  | .remove a => .command (.remove a)
  | .begin a _ => .lifecycle .begin a
  | .iter a _ => .lifecycle .iter a
  | .finish a _ => .lifecycle .finish a
  | .divert a | .divertLand a _ => .lifecycle .divert a
  | .leave a => .lifecycle .leave a
  | .unload a => .lifecycle .unload a

def Row.pc (r : Row V) : Id := match r.phase with | .reloading pc _ _ => pc | _ => default
def Row.view (r : Row V) : View := r.phase.committed.getD (fun _ => default)
def Row.stack (r : Row V) := r.phase.accumulator

end CordisClojure
