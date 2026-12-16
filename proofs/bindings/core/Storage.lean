import Cordis.Repairs.GuardedHistory

/- Extensional semantics of the persistent maps, tagged phases and stored
   captures used by the Clojure kernel. This module is development-only. -/
namespace CordisClojure
open Cordis
open Cordis.Repairs

structure Id where
  ns : Option String
  name : String
  deriving DecidableEq, Inhabited

abbrev Decl := Calculus.Component Id Id
abbrev View := Calculus.View Id Id
abbrev Token (V : Type) := Stages.Inverse Id Id V
abbrev Capture (V : Type) := IncarnationReplay.Capture Id Id V
abbrev Phase (V : Type) := Calculus.Phase Id Id Id (Capture V)
abbrev F (V : Type) := Calculus.Fiber Id Id V Id (Token V) Unit
abbrev R (V : Type) := Calculus.Registry Id Id V Id (Token V) Unit
abbrev Program (V : Type) := Id → Stages.Instruction Id Id V Id Unit

structure Row (V : Type) where
  birth : Nat
  component : Decl
  parent : Option Id
  table : Id → Option V
  retired : Bool
  phase : Phase V

abbrev Rows (V : Type) := Id → Option (Row V)
variable {V : Type}

def barePhase : Phase V → Calculus.Phase Id Id Id (Token V)
  | .inactive => .inactive
  | .reloading pc stack view => .reloading pc (stack.map (·.token)) view
  | .active stack view => .active (stack.map (·.token)) view
  | .unloading stack view => .unloading (stack.map (·.token)) view

def Row.bare (r : Row V) : F V :=
  ⟨r.component, r.parent, r.table, r.retired, barePhase r.phase⟩

def registry (s : Rows V) : R V := fun a => (s a).map Row.bare
def birth (s : Rows V) (a : Id) := (s a).map Row.birth
def stackAt (s : Rows V) (a : Id) := ((s a).map (·.phase.accumulator)).getD []
def notes (s : Rows V) : Repairs.Vestigial.CutNotes Id Id V := (birth s, stackAt s)

def setAt {A : Type} (m : Id → A) (k : Id) (v : A) : Id → A :=
  fun q => if q = k then v else m q

def edit (s : Rows V) (a : Id) (f : Row V → Row V) := setAt s a ((s a).map f)
def plant (s : Rows V) (a : Id) (d : Decl) (p : Option Id) (n : Nat) :=
  setAt s a (some ⟨n, d, p, fun _ => none, false, .inactive⟩)
def erase (s : Rows V) (a : Id) := setAt s a none
def retire (s : Rows V) (a : Id) := edit s a fun r => { r with retired := true }
def control (s : Rows V) (a : Id) (p : Phase V) := edit s a fun r => { r with phase := p }
def write (s : Rows V) (a k : Id) (v : Option V) :=
  edit s a fun r => { r with table := setAt r.table k v }

def current (s : Rows V) (a : Id) (n : Nat) := birth s a = some n
def insertable (s : Rows V) (a : Id) (d : Decl) : Prop :=
  s a = none ∧ ∀ b r, s b = some r → ∀ k, d.provides k → ¬ r.component.provides k
def target (s : Rows V) (r : Row V) (v : View) : Prop :=
  r.retired = false ∧ ∀ k, r.component.requires k →
    ∃ p, s (v k) = some p ∧ p.phase.available ∧ p.table k ≠ none
def relied (s : Rows V) (a : Id) : Prop :=
  ∃ b r v k, b ≠ a ∧ s b = some r ∧ r.phase.committed = some v ∧ r.component.requires k ∧ v k = a
def removable (s : Rows V) (a : Id) (r : Row V) : Prop :=
  r.retired = true ∧ r.phase = .inactive ∧ (∀ k, r.table k = none) ∧
  ∀ b p, s b = some p → p.parent ≠ some a

@[simp] theorem registry_at {s : Rows V} {a r} (h : s a = some r) :
    registry s a = some r.bare := by simp [registry, h]

@[simp] theorem registry_plant (s : Rows V) (a d p n) :
    registry (plant s a d p n) = Calculus.put (registry s) a (Calculus.fresh d p) := by
  funext q; by_cases h : q = a <;> simp [plant, setAt, registry, Calculus.put, h, Row.bare, barePhase, Calculus.fresh]

@[simp] theorem registry_erase (s : Rows V) (a) :
    registry (erase s a) = Calculus.erase (registry s) a := by
  funext q; by_cases h : q = a <;> simp [erase, setAt, registry, Calculus.erase, h]

theorem project_edit (s : Rows V) (a : Id) (f : Row V → Row V) (g : F V → F V)
    (same : ∀ r, (f r).bare = g r.bare) :
    registry (edit s a f) = Calculus.modify (registry s) a g := by
  funext q
  by_cases h : q = a
  · subst q; cases entry : s a <;> simp [registry, edit, setAt, Calculus.modify, entry, same]
  · simp [registry, edit, setAt, Calculus.modify, h]

@[simp] theorem registry_retire (s : Rows V) (a) :
    registry (retire s a) = Calculus.retire (registry s) a := project_edit _ _ _ _ (fun _ => rfl)
@[simp] theorem registry_control (s : Rows V) (a p) :
    registry (control s a p) = Calculus.mark (registry s) a (barePhase p) := project_edit _ _ _ _ (fun _ => rfl)
@[simp] theorem registry_write (s : Rows V) (a k v) :
    registry (write s a k v) = Stages.write (registry s) a k v := project_edit _ _ _ _ (fun _ => rfl)

theorem insertable_spec {s : Rows V} {a d} (h : insertable s a d) {p : Option Id}
    (parent : ∀ b, p = some b → s b ≠ none) : Calculus.Insertable (registry s) a d p := by
  refine ⟨by simp [registry, h.1], ?_, ?_⟩
  · simpa [registry] using parent
  · intro b k; cases atB : s b with
    | none => simp [registry, atB]
    | some entry => simpa [registry, atB, Row.bare] using h.2 b entry atB k

@[simp] theorem bare_available (p : Phase V) : (barePhase p).available ↔ p.available := by cases p <;> rfl
@[simp] theorem bare_committed (p : Phase V) : (barePhase p).committed = p.committed := by cases p <;> rfl
@[simp] theorem bare_accumulator (p : Phase V) :
    (barePhase p).accumulator = p.accumulator.map (·.token) := by cases p <;> rfl

theorem target_spec {s : Rows V} {a r v} (h : s a = some r) :
    target s r v ↔ Calculus.Target (registry s) a v := by
  simp only [target, Calculus.Target, registry_at h, Row.bare, and_congr_right_iff]
  intro _
  apply forall_congr'; intro k
  apply forall_congr'; intro _
  cases found : s (v k) <;> simp [registry, found, Row.bare]

theorem relied_spec (s : Rows V) (a : Id) : relied s a ↔ Calculus.Relied (registry s) a := by
  constructor
  · rintro ⟨b, r, v, k, ne, found, committed, req, route⟩
    refine ⟨b, ne, ?_⟩
    simpa [registry, found, Row.bare, committed] using (show ∃ j, r.component.requires j ∧ v j = a from ⟨k, req, route⟩)
  · rintro ⟨b, ne, uses⟩
    cases found : s b with
    | none => simp [registry, found] at uses
    | some r =>
      cases committed : r.phase.committed with
      | none => simp [registry, found, Row.bare, committed] at uses
      | some v =>
        obtain ⟨k, req, route⟩ := (by simpa [registry, found, Row.bare, committed] using uses :
          ∃ k, r.component.requires k ∧ v k = a)
        exact ⟨b, r, v, k, ne, found, committed, req, route⟩

theorem removable_spec {s : Rows V} {a r} (found : s a = some r) (h : removable s a r) :
    Calculus.Removable (registry s) a := by
  obtain ⟨retired, inactive, empty, leaf⟩ := h
  simp only [Calculus.Removable, registry_at found, Row.bare, retired, inactive, barePhase, true_and]
  refine ⟨empty, ?_⟩
  intro child; cases entry : s child with
  | none => simp [registry, entry]
  | some row => simpa [registry, entry, Row.bare] using leaf child row entry

/-! Indexed kernel state and inductive index invariants. -/

structure State (V : Type) where
  rows : Rows V
  provided : Id → Prop
  reliedBy : Id → Id → Prop
  children : Id → Id → Prop

def initialState : State V :=
  ⟨fun _ => none, fun _ => False, fun _ _ => False, fun _ _ => False⟩

structure WellIndexed (s : State V) : Prop where
  disjoint : ∀ a b ra rb k, s.rows a = some ra → s.rows b = some rb →
    ra.component.provides k = true → rb.component.provides k = true → a = b
  provided_iff : ∀ k, s.provided k ↔ ∃ a r, s.rows a = some r ∧ r.component.provides k = true
  reliedBy_iff : ∀ p c, s.reliedBy p c ↔
    c ≠ p ∧ ∃ r v k, s.rows c = some r ∧ r.phase.committed = some v ∧
      r.component.requires k = true ∧ v k = p
  children_iff : ∀ p c, s.children p c ↔ ∃ r, s.rows c = some r ∧ r.parent = some p

theorem wellIndexed_initial : WellIndexed (initialState (V := V)) where
  disjoint := by intro _ _ _ _ _ h; cases h
  provided_iff := by intro k; simp [initialState]
  reliedBy_iff := by intro p c; simp [initialState]
  children_iff := by intro p c; simp [initialState]

def plantState (s : State V) (a : Id) (d : Decl) (p : Option Id) (n : Nat) : State V where
  rows := plant s.rows a d p n
  provided := fun k => s.provided k ∨ d.provides k = true
  reliedBy := s.reliedBy
  children := match p with
    | none => s.children
    | some par => fun q c => s.children q c ∨ (q = par ∧ c = a)

def eraseState (s : State V) (a : Id) (row : Row V) : State V where
  rows := erase s.rows a
  provided := fun k => s.provided k ∧ row.component.provides k ≠ true
  reliedBy := s.reliedBy
  children := match row.parent with
    | none => s.children
    | some par => fun q c => s.children q c ∧ ¬(q = par ∧ c = a)

def retireState (s : State V) (a : Id) : State V :=
  { s with rows := retire s.rows a }

def controlState (s : State V) (a : Id) (p : Phase V) : State V :=
  { s with rows := control s.rows a p }

def writeState (s : State V) (a k : Id) (v : Option V) : State V :=
  { s with rows := write s.rows a k v }

def beginState (s : State V) (a : Id) (row : Row V) (v : View) : State V where
  rows := control s.rows a (.reloading row.component.entry [] v)
  provided := s.provided
  reliedBy := fun p c => s.reliedBy p c ∨
    (c = a ∧ c ≠ p ∧ ∃ k, row.component.requires k = true ∧ v k = p)
  children := s.children

def unloadState (s : State V) (rows' : Rows V) (a : Id) (row : Row V) (v : View) : State V where
  rows := control rows' a .inactive
  provided := s.provided
  reliedBy := fun p c => s.reliedBy p c ∧
    ¬(c = a ∧ c ≠ p ∧ ∃ k, row.component.requires k = true ∧ v k = p)
  children := s.children

theorem wellIndexed_plant {s : State V} (wi : WellIndexed s) {a : Id} {d : Decl}
    (room : insertable s.rows a d) (p : Option Id) (n : Nat) :
    WellIndexed (plantState s a d p n) where
  disjoint := by
    intro x y rx ry k hx hy kx ky
    by_cases ex : x = a <;> by_cases ey : y = a
    · exact ex.trans ey.symm
    · subst ex
      simp only [plantState, plant, setAt, ite_true, Option.some.injEq] at hx
      simp only [plantState, plant, setAt, if_neg ey] at hy
      subst hx
      exact False.elim (room.2 y ry hy k kx ky)
    · subst ey
      simp only [plantState, plant, setAt, if_neg ex] at hx
      simp only [plantState, plant, setAt, ite_true, Option.some.injEq] at hy
      subst hy
      exact False.elim (room.2 x rx hx k ky kx)
    · simp only [plantState, plant, setAt, if_neg ex] at hx
      simp only [plantState, plant, setAt, if_neg ey] at hy
      exact wi.disjoint x y rx ry k hx hy kx ky
  provided_iff := by
    intro k
    simp only [plantState, wi.provided_iff]
    constructor
    · rintro (⟨b, r, hb, hk⟩ | hk)
      · have ne : b ≠ a := fun eq => by rw [eq, room.1] at hb; cases hb
        exact ⟨b, r, by simp [plant, setAt, ne, hb], hk⟩
      · exact ⟨a, ⟨n, d, p, fun _ => none, false, .inactive⟩, by simp [plant, setAt], hk⟩
    · rintro ⟨b, r, hb, hk⟩
      by_cases eq : b = a
      · subst eq; simp only [plant, setAt, ite_true, Option.some.injEq] at hb
        subst hb; exact .inr hk
      · simp only [plant, setAt, if_neg eq] at hb
        exact .inl ⟨b, r, hb, hk⟩
  reliedBy_iff := by
    intro q c
    simp only [plantState, wi.reliedBy_iff]
    constructor
    · rintro ⟨ne, r, v, k, hc, comm, req, route⟩
      have cne : c ≠ a := fun eq => by rw [eq, room.1] at hc; cases hc
      exact ⟨ne, r, v, k, by simp [plant, setAt, cne, hc], comm, req, route⟩
    · rintro ⟨ne, r, v, k, hc, comm, req, route⟩
      by_cases eq : c = a
      · subst eq; simp only [plant, setAt, ite_true, Option.some.injEq] at hc
        subst hc; simp [Calculus.Phase.committed] at comm
      · simp only [plant, setAt, if_neg eq] at hc
        exact ⟨ne, r, v, k, hc, comm, req, route⟩
  children_iff := by
    intro q c
    cases p with
    | none =>
      simp only [plantState, wi.children_iff]
      constructor
      · rintro ⟨r, hc, hp⟩
        have cne : c ≠ a := fun eq => by rw [eq, room.1] at hc; cases hc
        exact ⟨r, by simp [plant, setAt, cne, hc], hp⟩
      · rintro ⟨r, hc, hp⟩
        by_cases eq : c = a
        · subst eq; simp only [plant, setAt, ite_true, Option.some.injEq] at hc
          subst hc; simp at hp
        · simp only [plant, setAt, if_neg eq] at hc
          exact ⟨r, hc, hp⟩
    | some par =>
      simp only [plantState, wi.children_iff]
      constructor
      · rintro (⟨r, hc, hp⟩ | ⟨rfl, rfl⟩)
        · have cne : c ≠ a := fun eq => by rw [eq, room.1] at hc; cases hc
          exact ⟨r, by simp [plant, setAt, cne, hc], hp⟩
        · exact ⟨⟨n, d, some q, fun _ => none, false, .inactive⟩, by simp [plant, setAt], rfl⟩
      · rintro ⟨r, hc, hp⟩
        by_cases eq : c = a
        · subst eq; simp only [plant, setAt, ite_true, Option.some.injEq] at hc
          subst hc; simp only [Option.some.injEq] at hp
          exact .inr ⟨hp.symm, rfl⟩
        · simp only [plant, setAt, if_neg eq] at hc
          exact .inl ⟨r, hc, hp⟩

theorem wellIndexed_erase {s : State V} (wi : WellIndexed s) {a : Id} {row : Row V}
    (found : s.rows a = some row) (inactive : row.phase = .inactive) :
    WellIndexed (eraseState s a row) where
  disjoint := by
    intro x y rx ry k hx hy kx ky
    by_cases ex : x = a
    · subst ex; simp [eraseState, erase, setAt] at hx
    · by_cases ey : y = a
      · subst ey; simp [eraseState, erase, setAt] at hy
      · simp only [eraseState, erase, setAt, if_neg ex] at hx
        simp only [eraseState, erase, setAt, if_neg ey] at hy
        exact wi.disjoint x y rx ry k hx hy kx ky
  provided_iff := by
    intro k
    simp only [eraseState, wi.provided_iff]
    constructor
    · rintro ⟨⟨b, r, hb, hk⟩, notRow⟩
      have ne : b ≠ a := fun eq => by
        subst eq; rw [found] at hb; cases hb; exact notRow hk
      exact ⟨b, r, by simp [erase, setAt, ne, hb], hk⟩
    · rintro ⟨b, r, hb, hk⟩
      by_cases eq : b = a
      · subst eq; simp [erase, setAt] at hb
      · simp only [erase, setAt, if_neg eq] at hb
        refine ⟨⟨b, r, hb, hk⟩, fun rowK => eq (wi.disjoint b a r row k hb found hk rowK)⟩
  reliedBy_iff := by
    intro q c
    simp only [eraseState, wi.reliedBy_iff]
    constructor
    · rintro ⟨ne, r, v, k, hc, comm, req, route⟩
      have cne : c ≠ a := fun eq => by
        subst eq; rw [found] at hc; cases hc; simp [inactive, Calculus.Phase.committed] at comm
      exact ⟨ne, r, v, k, by simp [erase, setAt, cne, hc], comm, req, route⟩
    · rintro ⟨ne, r, v, k, hc, comm, req, route⟩
      by_cases eq : c = a
      · subst eq; simp [erase, setAt] at hc
      · simp only [erase, setAt, if_neg eq] at hc
        exact ⟨ne, r, v, k, hc, comm, req, route⟩
  children_iff := by
    intro q c
    cases hp : row.parent with
    | none =>
      simp only [eraseState, hp, wi.children_iff]
      constructor
      · rintro ⟨r, hc, hpar⟩
        have cne : c ≠ a := fun eq => by
          subst eq; rw [found] at hc; cases hc; rw [hp] at hpar; cases hpar
        exact ⟨r, by simp [erase, setAt, cne, hc], hpar⟩
      · rintro ⟨r, hc, hpar⟩
        by_cases eq : c = a
        · subst eq; simp [erase, setAt] at hc
        · simp only [erase, setAt, if_neg eq] at hc
          exact ⟨r, hc, hpar⟩
    | some par =>
      simp only [eraseState, hp, wi.children_iff]
      constructor
      · rintro ⟨⟨r, hc, hpar⟩, notThis⟩
        have cne : c ≠ a := fun eq => by
          subst eq; rw [found] at hc; cases hc
          rw [hp] at hpar; exact notThis ⟨(Option.some.inj hpar).symm, rfl⟩
        exact ⟨r, by simp [erase, setAt, cne, hc], hpar⟩
      · rintro ⟨r, hc, hpar⟩
        by_cases eq : c = a
        · subst eq; simp [erase, setAt] at hc
        · simp only [erase, setAt, if_neg eq] at hc
          exact ⟨⟨r, hc, hpar⟩, fun ⟨_, ceq⟩ => eq ceq⟩

theorem wellIndexed_of_same_structure {s : State V} (wi : WellIndexed s) {rows' : Rows V}
    (sameDom : ∀ q, (rows' q).isSome = (s.rows q).isSome)
    (sameComp : ∀ q r r', s.rows q = some r → rows' q = some r' → r'.component = r.component)
    (sameParent : ∀ q r r', s.rows q = some r → rows' q = some r' → r'.parent = r.parent)
    (sameComm : ∀ q r r', s.rows q = some r → rows' q = some r' → r'.phase.committed = r.phase.committed) :
    WellIndexed { s with rows := rows' } where
  disjoint := by
    intro x y rx ry k hx hy kx ky
    dsimp only at hx hy
    obtain ⟨rx0, hrx0⟩ := Option.isSome_iff_exists.mp (by rw [← sameDom x, hx]; rfl)
    obtain ⟨ry0, hry0⟩ := Option.isSome_iff_exists.mp (by rw [← sameDom y, hy]; rfl)
    rw [sameComp x rx0 rx hrx0 hx] at kx
    rw [sameComp y ry0 ry hry0 hy] at ky
    exact wi.disjoint x y rx0 ry0 k hrx0 hry0 kx ky
  provided_iff := by
    intro k
    dsimp only
    rw [wi.provided_iff]
    constructor
    · rintro ⟨a, r, ha, hk⟩
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp (by rw [sameDom a, ha]; rfl)
      exact ⟨a, r', hr', by rw [sameComp a r r' ha hr']; exact hk⟩
    · rintro ⟨a, r', ha, hk⟩
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (by rw [← sameDom a, ha]; rfl)
      exact ⟨a, r, hr, by rw [← sameComp a r r' hr ha]; exact hk⟩
  reliedBy_iff := by
    intro p c
    dsimp only
    rw [wi.reliedBy_iff]
    constructor
    · rintro ⟨ne, r, v, k, hc, comm, req, route⟩
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp (by rw [sameDom c, hc]; rfl)
      exact ⟨ne, r', v, k, hr', by rw [sameComm c r r' hc hr']; exact comm,
             by rw [sameComp c r r' hc hr']; exact req, route⟩
    · rintro ⟨ne, r', v, k, hc, comm, req, route⟩
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (by rw [← sameDom c, hc]; rfl)
      exact ⟨ne, r, v, k, hr, by rw [← sameComm c r r' hr hc]; exact comm,
             by rw [← sameComp c r r' hr hc]; exact req, route⟩
  children_iff := by
    intro p c
    dsimp only
    rw [wi.children_iff]
    constructor
    · rintro ⟨r, hc, hp⟩
      obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.mp (by rw [sameDom c, hc]; rfl)
      exact ⟨r', hr', by rw [sameParent c r r' hc hr']; exact hp⟩
    · rintro ⟨r', hc, hp⟩
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (by rw [← sameDom c, hc]; rfl)
      exact ⟨r, hr, by rw [← sameParent c r r' hr hc]; exact hp⟩

theorem wellIndexed_edit {s : State V} (wi : WellIndexed s) (a : Id) (f : Row V → Row V)
    (sameComp : ∀ r, (f r).component = r.component)
    (sameParent : ∀ r, (f r).parent = r.parent)
    (sameComm : ∀ r, s.rows a = some r → (f r).phase.committed = r.phase.committed) :
    WellIndexed { s with rows := edit s.rows a f } := by
  apply wellIndexed_of_same_structure wi
  · intro q; by_cases eq : q = a
    · subst eq; cases h : s.rows q <;> simp [edit, setAt, h]
    · simp [edit, setAt, eq]
  · intro q r r' hr hr'
    by_cases eq : q = a
    · subst eq; simp [edit, setAt, hr] at hr'; subst hr'; exact sameComp r
    · simp [edit, setAt, eq] at hr'; rw [hr] at hr'; cases hr'; rfl
  · intro q r r' hr hr'
    by_cases eq : q = a
    · subst eq; simp [edit, setAt, hr] at hr'; subst hr'; exact sameParent r
    · simp [edit, setAt, eq] at hr'; rw [hr] at hr'; cases hr'; rfl
  · intro q r r' hr hr'
    by_cases eq : q = a
    · subst eq; simp [edit, setAt, hr] at hr'; subst hr'; exact sameComm r hr
    · simp [edit, setAt, eq] at hr'; rw [hr] at hr'; cases hr'; rfl

theorem wellIndexed_retire {s : State V} (wi : WellIndexed s) (a : Id) :
    WellIndexed (retireState s a) :=
  wellIndexed_edit wi a _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

theorem wellIndexed_write {s : State V} (wi : WellIndexed s) (a k : Id) (v : Option V) :
    WellIndexed (writeState s a k v) :=
  wellIndexed_edit wi a _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

theorem wellIndexed_control_same_view {s : State V} (wi : WellIndexed s) {a : Id} {row : Row V}
    {p : Phase V} (found : s.rows a = some row) (sameView : p.committed = row.phase.committed) :
    WellIndexed (controlState s a p) :=
  wellIndexed_edit wi a _ (fun _ => rfl) (fun _ => rfl)
    (fun r hr => by rw [found] at hr; cases hr; exact sameView)

theorem wellIndexed_begin {s : State V} (wi : WellIndexed s) {a : Id} {row : Row V}
    (found : s.rows a = some row) (inactive : row.phase = .inactive) (v : View) :
    WellIndexed (beginState s a row v) where
  disjoint := by
    intro x y rx ry k hx hy kx ky
    by_cases ex : x = a <;> by_cases ey : y = a
    · exact ex.trans ey.symm
    · subst ex; simp [beginState, control, edit, setAt, found] at hx
      simp [beginState, control, edit, setAt, ey] at hy
      subst hx; exact wi.disjoint x y row ry k found hy kx ky
    · subst ey; simp [beginState, control, edit, setAt, ex] at hx
      simp [beginState, control, edit, setAt, found] at hy
      subst hy; exact wi.disjoint x y rx row k hx found kx ky
    · simp [beginState, control, edit, setAt, ex] at hx
      simp [beginState, control, edit, setAt, ey] at hy
      exact wi.disjoint x y rx ry k hx hy kx ky
  provided_iff := by
    intro k; simp only [beginState, wi.provided_iff]
    constructor
    · rintro ⟨q, r, hq, hk⟩
      by_cases eq : q = a
      · subst eq; rw [found] at hq; cases hq
        exact ⟨q, { row with phase := .reloading row.component.entry [] v }, by simp [control, edit, setAt, found], hk⟩
      · exact ⟨q, r, by simp [control, edit, setAt, eq, hq], hk⟩
    · rintro ⟨q, r, hq, hk⟩
      by_cases eq : q = a
      · subst eq; simp [control, edit, setAt, found] at hq; subst hq
        exact ⟨q, row, found, hk⟩
      · simp [control, edit, setAt, eq] at hq
        exact ⟨q, r, hq, hk⟩
  reliedBy_iff := by
    intro p c; simp only [beginState, wi.reliedBy_iff]
    constructor
    · rintro (⟨ne, r, w, k, hc, comm, req, route⟩ | ⟨rfl, ne, k, req, route⟩)
      · have cne : c ≠ a := fun eq => by
          subst eq; rw [found] at hc; cases hc; simp [inactive, Calculus.Phase.committed] at comm
        exact ⟨ne, r, w, k, by simp [control, edit, setAt, cne, hc], comm, req, route⟩
      · exact ⟨ne, { row with phase := .reloading row.component.entry [] v }, v, k, by simp [control, edit, setAt, found], rfl, req, route⟩
    · rintro ⟨ne, r, w, k, hc, comm, req, route⟩
      by_cases eq : c = a
      · subst eq; simp [control, edit, setAt, found] at hc; subst hc
        simp only [Calculus.Phase.committed, Option.some.injEq] at comm; subst comm
        exact .inr ⟨rfl, ne, k, req, route⟩
      · simp [control, edit, setAt, eq] at hc
        exact .inl ⟨ne, r, w, k, hc, comm, req, route⟩
  children_iff := by
    intro p c; simp only [beginState, wi.children_iff]
    constructor
    · rintro ⟨r, hc, hp⟩
      by_cases eq : c = a
      · subst eq; rw [found] at hc; cases hc
        exact ⟨{ row with phase := .reloading row.component.entry [] v }, by simp [control, edit, setAt, found], hp⟩
      · exact ⟨r, by simp [control, edit, setAt, eq, hc], hp⟩
    · rintro ⟨r, hc, hp⟩
      by_cases eq : c = a
      · subst eq; simp [control, edit, setAt, found] at hc; subst hc
        exact ⟨row, found, hp⟩
      · simp [control, edit, setAt, eq] at hc
        exact ⟨r, hc, hp⟩

theorem wellIndexed_unload {s : State V} {rows' : Rows V} (wi' : WellIndexed { s with rows := rows' })
    {a : Id} {row row' : Row V} {v : View}
    (found' : rows' a = some row')
    (sameComp : row'.component = row.component)
    (comm' : row'.phase.committed = some v) :
    WellIndexed (unloadState s rows' a row v) where
  disjoint := by
    intro x y rx ry k hx hy kx ky
    by_cases ex : x = a <;> by_cases ey : y = a
    · exact ex.trans ey.symm
    · subst ex; simp [unloadState, control, edit, setAt, found'] at hx
      simp [unloadState, control, edit, setAt, ey] at hy
      subst hx; exact wi'.disjoint x y row' ry k found' hy kx ky
    · subst ey; simp [unloadState, control, edit, setAt, ex] at hx
      simp [unloadState, control, edit, setAt, found'] at hy
      subst hy; exact wi'.disjoint x y rx row' k hx found' kx ky
    · simp [unloadState, control, edit, setAt, ex] at hx
      simp [unloadState, control, edit, setAt, ey] at hy
      exact wi'.disjoint x y rx ry k hx hy kx ky
  provided_iff := by
    intro k; simp only [unloadState]
    have hprov := wi'.provided_iff k
    dsimp only at hprov
    rw [hprov]
    constructor
    · rintro ⟨q, r, hq, hk⟩
      by_cases eq : q = a
      · subst eq; rw [found'] at hq; cases hq
        exact ⟨q, { row' with phase := .inactive }, by simp [control, edit, setAt, found'], hk⟩
      · exact ⟨q, r, by simp [control, edit, setAt, eq, hq], hk⟩
    · rintro ⟨q, r, hq, hk⟩
      by_cases eq : q = a
      · subst eq; simp [control, edit, setAt, found'] at hq; subst hq
        exact ⟨q, row', found', hk⟩
      · simp [control, edit, setAt, eq] at hq
        exact ⟨q, r, hq, hk⟩
  reliedBy_iff := by
    intro p c; simp only [unloadState]
    have hrel := wi'.reliedBy_iff p c
    dsimp only at hrel
    rw [hrel]
    constructor
    · rintro ⟨⟨ne, r, w, k, hc, comm, req, route⟩, notThis⟩
      have cne : c ≠ a := fun eq => by
        subst eq; rw [found'] at hc; cases hc
        rw [comm'] at comm; cases comm
        rw [sameComp] at req
        exact notThis ⟨rfl, ne, k, req, route⟩
      exact ⟨ne, r, w, k, by simp [control, edit, setAt, cne, hc], comm, req, route⟩
    · rintro ⟨ne, r, w, k, hc, comm, req, route⟩
      by_cases eq : c = a
      · subst eq; simp [control, edit, setAt, found'] at hc; subst hc
        simp [Calculus.Phase.committed] at comm
      · simp [control, edit, setAt, eq] at hc
        exact ⟨⟨ne, r, w, k, hc, comm, req, route⟩, fun ⟨ceq, _⟩ => eq ceq⟩
  children_iff := by
    intro p c; simp only [unloadState]
    have hch := wi'.children_iff p c
    dsimp only at hch
    rw [hch]
    constructor
    · rintro ⟨r, hc, hp⟩
      by_cases eq : c = a
      · subst eq; rw [found'] at hc; cases hc
        exact ⟨{ row' with phase := .inactive }, by simp [control, edit, setAt, found'], hp⟩
      · exact ⟨r, by simp [control, edit, setAt, eq, hc], hp⟩
    · rintro ⟨r, hc, hp⟩
      by_cases eq : c = a
      · subst eq; simp [control, edit, setAt, found'] at hc; subst hc
        exact ⟨row', found', hp⟩
      · simp [control, edit, setAt, eq] at hc
        exact ⟨r, hc, hp⟩

end CordisClojure
