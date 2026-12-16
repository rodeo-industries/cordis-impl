import Storage

namespace CordisClojure
open Cordis Cordis.Repairs
variable {V : Type}

@[simp] theorem eraseRows_some (s : Rows V) (a) : registry s a = none ↔ s a = none := by simp [registry]
@[simp] theorem birth_none (s : Rows V) (a) : birth s a = none ↔ s a = none := by simp [birth]

@[simp] theorem saved_registry (s : Rows V) (a) :
    PartialReplayRegistry.saved (registry s) a = (stackAt s a).map (·.token) := by
  cases h : s a <;> simp [PartialReplayRegistry.saved, registry, Row.bare, stackAt, h]

private theorem birth_edit (s : Rows V) (a) (f : Row V → Row V) (h : ∀ r, (f r).birth = r.birth) :
    birth (edit s a f) = birth s := by
  funext q; by_cases same : q = a
  · subst q; cases found : s a <;> simp [birth, edit, setAt, found, h]
  · simp [birth, edit, setAt, same]
private theorem stack_edit (s : Rows V) (a) (f : Row V → Row V) (h : ∀ r, (f r).phase = r.phase) :
    stackAt (edit s a f) = stackAt s := by
  funext q; by_cases same : q = a
  · subst q; cases found : s a <;> simp [stackAt, edit, setAt, found, h]
  · simp [stackAt, edit, setAt, same]

@[simp] theorem birth_control (s : Rows V) (a p) : birth (control s a p) = birth s :=
  birth_edit _ _ _ (fun _ => rfl)
@[simp] theorem birth_retire (s : Rows V) (a) : birth (retire s a) = birth s :=
  birth_edit _ _ _ (fun _ => rfl)
@[simp] theorem stack_retire (s : Rows V) (a) : stackAt (retire s a) = stackAt s :=
  stack_edit _ _ _ (fun _ => rfl)
@[simp] theorem birth_write (s : Rows V) (a k v) : birth (write s a k v) = birth s :=
  birth_edit _ _ _ (fun _ => rfl)
@[simp] theorem stack_write (s : Rows V) (a k v) : stackAt (write s a k v) = stackAt s :=
  stack_edit _ _ _ (fun _ => rfl)
@[simp] theorem stack_control_at {s : Rows V} {a r} (h : s a = some r) (p : Phase V) :
    stackAt (control s a p) a = p.accumulator := by simp [stackAt, control, edit, setAt, h]
@[simp] theorem stack_control_other (s : Rows V) {a q} (different : q ≠ a) (p) :
    stackAt (control s a p) q = stackAt s q := by simp [stackAt, control, edit, setAt, different]
@[simp] theorem stack_plant (s : Rows V) {a} (free : s a = none) (d p n) :
    stackAt (plant s a d p n) = stackAt s := by
  funext q; by_cases eq : q = a <;> simp [stackAt, plant, setAt, eq, free, Calculus.Phase.accumulator]

/-- The birth carried in a persistent row survives exactly as long as that row. -/
def BirthUpdate (s t : Rows V) (n : Nat) : Prop :=
  ∀ a, birth t a = (registry t a).map (fun _ => (birth s a).getD n)

theorem birth_update_iff (s t : Rows V) (n : Nat) :
    BirthUpdate s t n ↔ ∀ a row, t a = some row → row.birth = (birth s a).getD n := by
  constructor
  · intro h a row found; simpa [birth, registry, found] using h a
  · intro h a; cases found : t a with
    | none => simp [birth, registry, found]
    | some row => simpa [birth, registry, found] using h a row found

theorem same_birth_update {s t : Rows V} (same : birth t = birth s) (n) : BirthUpdate s t n := by
  intro a; rw [← same]; cases found : t a <;> simp [birth, registry, found]

theorem plant_birth_update {s : Rows V} {a} (free : s a = none) (d p n) :
    BirthUpdate s (plant s a d p n) n := by
  rw [birth_update_iff]
  intro q r found; by_cases eq : q = a
  · subst q; simp [plant, setAt] at found
    subst r; simp [birth, free]
  · simp only [plant, setAt, if_neg eq] at found; simp [birth, found]

theorem erase_birth_update (s : Rows V) (a n) : BirthUpdate s (erase s a) n := by
  rw [birth_update_iff]
  intro q r found
  by_cases eq : q = a <;> simp_all [erase, setAt, birth]

theorem transfer_birth_update {s t u : Rows V} {n} (h : BirthUpdate s t n) (same : birth u = birth t) :
    BirthUpdate s u n := by
  intro a
  have previous := h a
  rw [← same] at previous
  cases old : t a <;> cases new : u a <;> simp_all [registry, birth, funext_iff]

/-- These three cases exhaust the changes to the actor's actual saved word. -/
def StackUpdate (s t : Rows V) (a : Id) (n : Nat) : Prop :=
  (∀ q, q ≠ a → stackAt t q = stackAt s q) ∧
  (stackAt t a = [] ∨ stackAt t a = stackAt s a ∨
     ∃ token, stackAt t a = ⟨token, n⟩ :: stackAt s a)

theorem record_exact {s t : Rows V} {a n} (born : BirthUpdate s t n) (stack : StackUpdate s t a n) :
    notes t = Vestigial.noteStep (registry s) (registry t) a n (notes s) := by
  apply Prod.ext
  · exact funext born
  · funext q
    change stackAt t q = IncarnationReplay.advance (registry s) (registry t) a n (stackAt s) q
    by_cases eq : q = a
    · subst q
      rcases stack.2 with clear | keep | ⟨token, push⟩
      · simp [IncarnationReplay.advance, clear]
      · cases h : stackAt s a <;> simp [IncarnationReplay.advance, keep, h]
      · simp [IncarnationReplay.advance, push]
    · simpa [IncarnationReplay.advance, eq] using stack.1 q eq

def operateUndo (s : Rows V) (a k : Id) (inv : V → V) :=
  edit s a fun r => {r with table := setAt r.table k ((r.table k).map inv)}

instance (s : Rows V) (a : Id) (n : Nat) : Decidable (current s a n) :=
  inferInstanceAs (Decidable (birth s a = some n))

def recover (s : Rows V) (capture : Capture V) : Rows V :=
  match capture.token with
  | .unit => s
  | .restrict a k => write s a k none
  | .operate a k inv => operateUndo s a k inv
  | .retire a => if current s a capture.index then retire s a else s
  -- Birth is read from this working map. The lemmas below show why that is safe.

@[simp] theorem recover_birth (s : Rows V) (c : Capture V) : birth (recover s c) = birth s := by
  cases c with | mk token n =>
    cases token <;> simp [recover]
    · exact birth_edit _ _ _ (fun _ => rfl)
    · split <;> simp
@[simp] theorem recover_stack (s : Rows V) (c : Capture V) : stackAt (recover s c) = stackAt s := by
  cases c with | mk token n =>
    cases token <;> simp [recover]
    · exact stack_edit _ _ _ (fun _ => rfl)
    · split <;> simp

theorem recover_registry (s : Rows V) (c : Capture V) :
    registry (recover s c) = c.apply (birth s) (registry s) := by
  cases c with | mk token n =>
    cases token with
    | unit => rfl
    | restrict => simp [recover, IncarnationReplay.Capture.apply, Stages.undo, Stages.write]
    | operate a k inv =>
      apply project_edit
      intro r; rfl
    | retire a =>
      by_cases live : birth s a = some n <;> simp [recover, current, live, IncarnationReplay.Capture.apply]

def rewind (s : Rows V) (cs : List (Capture V)) := cs.foldl recover s

@[simp] theorem rewind_birth (s : Rows V) (cs : List (Capture V)) : birth (rewind s cs) = birth s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => exact (ih (recover s c)).trans (recover_birth s c)
@[simp] theorem rewind_stack (s : Rows V) (cs : List (Capture V)) : stackAt (rewind s cs) = stackAt s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => exact (ih (recover s c)).trans (recover_stack s c)

theorem rewind_registry (s : Rows V) (cs : List (Capture V)) :
    registry (rewind s cs) = IncarnationReplay.replay (birth s) cs (registry s) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    change registry (rewind (recover s c) cs) = _
    rw [ih, recover_birth, recover_registry]; rfl

theorem recover_wellIndexed {s : State V} (wi : WellIndexed s) (c : Capture V) :
    WellIndexed { s with rows := recover s.rows c } := by
  rcases c with ⟨tok, n⟩
  cases tok with
  | unit => exact wi
  | restrict a k => exact wellIndexed_write wi a k none
  | operate a k inv => exact wellIndexed_edit wi a _ (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  | retire a =>
    simp only [recover]
    split
    · exact wellIndexed_retire wi a
    · exact wi

theorem rewind_wellIndexed {s : State V} (wi : WellIndexed s) (cs : List (Capture V)) :
    WellIndexed { s with rows := rewind s.rows cs } := by
  induction cs generalizing s with
  | nil => exact wi
  | cons c cs ih =>
    exact ih (recover_wellIndexed wi c)

theorem recover_row_structure (s : Rows V) (c : Capture V) (a : Id) (r : Row V) (h : s a = some r) :
    ∃ r', recover s c a = some r' ∧ r'.component = r.component ∧ r'.phase = r.phase := by
  rcases c with ⟨tok, n⟩
  cases tok with
  | unit => exact ⟨r, h, rfl, rfl⟩
  | restrict q k =>
    by_cases eq : q = a
    · subst eq; exact ⟨{ r with table := setAt r.table k none }, by simp [recover, write, edit, setAt, h], rfl, rfl⟩
    · exact ⟨r, by simp [recover, write, edit, setAt, Ne.symm eq, h], rfl, rfl⟩
  | operate q k inv =>
    by_cases eq : q = a
    · subst eq; exact ⟨{ r with table := setAt r.table k ((r.table k).map inv) }, by simp [recover, operateUndo, edit, setAt, h], rfl, rfl⟩
    · exact ⟨r, by simp [recover, operateUndo, edit, setAt, Ne.symm eq, h], rfl, rfl⟩
  | retire q =>
    simp only [recover]
    split
    · by_cases eq : q = a
      · subst eq; exact ⟨{ r with retired := true }, by simp [retire, edit, setAt, h], rfl, rfl⟩
      · exact ⟨r, by simp [retire, edit, setAt, Ne.symm eq, h], rfl, rfl⟩
    · exact ⟨r, h, rfl, rfl⟩

theorem rewind_row_structure (s : Rows V) (cs : List (Capture V)) (a : Id) (r : Row V) (h : s a = some r) :
    ∃ r', rewind s cs a = some r' ∧ r'.component = r.component ∧ r'.phase = r.phase := by
  induction cs generalizing s r with
  | nil => exact ⟨r, h, rfl, rfl⟩
  | cons c cs ih =>
    obtain ⟨r1, h1, hc1, hp1⟩ := recover_row_structure s c a r h
    obtain ⟨r2, h2, hc2, hp2⟩ := ih (recover s c) r1 h1
    exact ⟨r2, h2, hc2.trans hc1, hp2.trans hp1⟩

end CordisClojure
