import CordisHost.Slot
import CordisHost.Compiler
import Cordis.AxiomAudit

/-!
Host quiescence scheduler (`quiesce-teardown` + `quiesce-activate` in `cordis.registry`):
termination measures, `Relied`-ordered teardown progress, quiescence postconditions,
`:active-providers` publication exactness, and ranked-attachment schedule confluence.
-/
namespace CordisHost.Quiescence

open CordisHost.Slot CordisHost.Compiler

/-- Coarse fiber lifecycle phase matching `cordis.core` / `cordis.registry`. -/
inductive FiberPhase where
  | inactive
  | reloading (remainingStages : Nat)
  | active
  | unloading
  deriving DecidableEq, Repr

/-! ### 1. Teardown Termination Measure & Acyclic Unload Progress -/

/-- Monotonic weight assigned to each actor slot during `quiesce-teardown`:
`active/reloading = 3`, `unloading = 2`, `inactive = 1`, `absent = 0`. -/
def teardownWeight : Option FiberPhase → Nat
  | some .active => 3
  | some (.reloading _) => 3
  | some .unloading => 2
  | some .inactive => 1
  | none => 0

/-- Total teardown measure summed over a finite actor universe. -/
def teardownMeasure {Actor : Type} (actors : List Actor) (st : Actor → Option FiberPhase) : Nat :=
  (actors.map (fun a => teardownWeight (st a))).sum

/-- A single host teardown transition on actor `a`:
- `:leave`: `active → unloading` (3 → 2)
- `:divert`: `reloading _ → unloading` (3 → 2)
- `:unload`: `unloading → inactive` (2 → 1) — note: retiring children does not change phase weights!
- `:remove`: `inactive → none` (1 → 0) -/
inductive TeardownStep {Actor : Type} (st st' : Actor → Option FiberPhase) (a : Actor) : Prop
  | leave (h : st a = some .active) (upd : st' a = some .unloading)
      (other : ∀ b, b ≠ a → st' b = st b)
  | divert {rem} (h : st a = some (.reloading rem)) (upd : st' a = some .unloading)
      (other : ∀ b, b ≠ a → st' b = st b)
  | unload (h : st a = some .unloading) (upd : st' a = some .inactive)
      (other : ∀ b, b ≠ a → st' b = st b)
  | remove (h : st a = some .inactive) (upd : st' a = none)
      (other : ∀ b, b ≠ a → st' b = st b)

private theorem sum_map_le_of_pointwise {α : Type} {f g : α → Nat} {xs : List α}
    (hle : ∀ x ∈ xs, g x ≤ f x) : (xs.map g).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := hle y (.head ys)
    have h2 := ih (fun z hz => hle z (.tail y hz))
    omega

private theorem sum_map_lt_of_pointwise {α : Type} {f g : α → Nat} {xs : List α}
    (hle : ∀ x ∈ xs, g x ≤ f x)
    (hlt : ∃ x ∈ xs, g x < f x) :
    (xs.map g).sum < (xs.map f).sum := by
  induction xs with
  | nil => obtain ⟨_, h, _⟩ := hlt; cases h
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨w, hw, hltw⟩ := hlt
    rcases List.mem_cons.mp hw with rfl | hmem
    · have hsum := sum_map_le_of_pointwise (fun z hz => hle z (.tail w hz))
      omega
    · have h1 := hle y (.head ys)
      have h2 := ih (fun u hu => hle u (.tail y hu)) ⟨w, hmem, hltw⟩
      omega

/-- Every teardown step strictly decreases `teardownMeasure` (proving `quiesce-teardown`
terminates in at most `3 * actors.length` steps). -/
theorem teardownStep_decreases {Actor : Type} {actors : List Actor}
    {st st' : Actor → Option FiberPhase} {a : Actor}
    (ha : a ∈ actors) (step : TeardownStep st st' a) :
    teardownMeasure actors st' < teardownMeasure actors st := by
  unfold teardownMeasure
  apply sum_map_lt_of_pointwise
  · intro x _
    by_cases eq : x = a
    · subst eq
      cases step with
      | leave h upd _ => simp [h, upd, teardownWeight]
      | divert h upd _ => simp [h, upd, teardownWeight]
      | unload h upd _ => simp [h, upd, teardownWeight]
      | remove h upd _ => simp [h, upd, teardownWeight]
    · cases step with
      | leave _ _ oth => rw [oth x eq]; exact Nat.le_refl _
      | divert _ _ oth => rw [oth x eq]; exact Nat.le_refl _
      | unload _ _ oth => rw [oth x eq]; exact Nat.le_refl _
      | remove _ _ oth => rw [oth x eq]; exact Nat.le_refl _
  · refine ⟨a, ha, ?_⟩
    cases step with
    | leave h upd _ => simp [h, upd, teardownWeight]
    | divert h upd _ => simp [h, upd, teardownWeight]
    | unload h upd _ => simp [h, upd, teardownWeight]
    | remove h upd _ => simp [h, upd, teardownWeight]

/-- Teardown measure is bounded above by `3 * actors.length`. -/
theorem teardownMeasure_le {Actor : Type} (actors : List Actor) (st : Actor → Option FiberPhase) :
    teardownMeasure actors st ≤ 3 * actors.length := by
  unfold teardownMeasure
  induction actors with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx : teardownWeight (st x) ≤ 3 := by
      cases st x with
      | none => simp [teardownWeight]
      | some ph => cases ph <;> simp [teardownWeight]
    omega

/-- Any nonempty finite set of unloading actors under a ranked/acyclic reliance relation
(`GuardedHistory.Trace.support_ranked` supplies a rank `ord : Actor → Nat` with
`ReliesOn b a → ord a < ord b`) contains an unrelied unloading actor ready for `:unload`. -/
theorem exists_unrelied_unloading {Actor : Type}
    (unloading : List Actor) (hne : unloading ≠ [])
    (ReliesOn : Actor → Actor → Prop)
    (rank : Actor → Nat)
    (ranked : ∀ b a, ReliesOn b a → rank a < rank b) :
    ∃ u ∈ unloading, ∀ b ∈ unloading, ¬ ReliesOn b u := by
  -- Pick an element of `unloading` with MAXIMUM rank (since `ReliesOn b u → rank u < rank b`,
  -- a maximal-rank element cannot be relied on by any element of `unloading`).
  have aux : ∀ (xs : List Actor), xs ≠ [] → ∃ u ∈ xs, ∀ b ∈ xs, rank b ≤ rank u := by
    intro xs
    induction xs with
    | nil => intro h; exact False.elim (h rfl)
    | cons y ys ih =>
      intro _
      cases ys with
      | nil =>
        refine ⟨y, .head _, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | h
        · exact Nat.le_refl _
        · cases h
      | cons z zs =>
        obtain ⟨m, hm, hmax⟩ := ih (by simp)
        by_cases hcmp : rank y ≤ rank m
        · refine ⟨m, .tail y hm, fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hcmp
          · exact hmax b hb'
        · refine ⟨y, .head _, fun b hb => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact Nat.le_refl _
          · have := hmax b hb'; omega
  obtain ⟨u, hu, hmax⟩ := aux unloading hne
  refine ⟨u, hu, fun b hb hrel => ?_⟩
  have hlt := ranked b u hrel
  have hle := hmax b hb
  omega

/-- Global unload progress theorem connecting `quiesce-teardown`'s priority order (`:leave`
and `:divert` run BEFORE `:unload`) to `relied-on?` across ALL committed views:
if every `:active` and `:reloading` fiber's committed view is non-stale (so none relies on
any `:unloading` fiber), and every unloading fiber in the cut belongs to `unloading`, then
any nonempty `unloading` list contains an actor `u` relied on by NO committed actor in the
entire cut. -/
theorem exists_unrelied_unloading_global {Actor : Type}
    (st : Actor → Option FiberPhase)
    (unloading : List Actor) (hne : unloading ≠ [])
    (allUnloading : ∀ b, st b = some .unloading ↔ b ∈ unloading)
    (ReliesOn : Actor → Actor → Prop)
    (reliedOnlyCommitted : ∀ b a, ReliesOn b a →
      st b = some .active ∨ (∃ rem, st b = some (.reloading rem)) ∨ st b = some .unloading)
    (noStaleCommitted : ∀ b a,
      (st b = some .active ∨ ∃ rem, st b = some (.reloading rem)) →
      st a = some .unloading → ¬ ReliesOn b a)
    (rank : Actor → Nat)
    (ranked : ∀ b a, ReliesOn b a → rank a < rank b) :
    ∃ u ∈ unloading, ∀ b, ¬ ReliesOn b u := by
  obtain ⟨u, hu, hnoUnl⟩ := exists_unrelied_unloading unloading hne ReliesOn rank ranked
  refine ⟨u, hu, fun b hrel => ?_⟩
  have huSt : st u = some .unloading := (allUnloading u).mpr hu
  rcases reliedOnlyCommitted b u hrel with hact | hrelPh | hunl
  · exact noStaleCommitted b u (.inl hact) huSt hrel
  · exact noStaleCommitted b u (.inr hrelPh) huSt hrel
  · exact hnoUnl b ((allUnloading b).mp hunl) hrel

/-! ### 2. Activation Lexicographic Termination Measure (`quiesce-activate`) -/

/-- Indicator for absent or inactive actors (component 1 of activation measure). -/
def notStartedWeight : Option FiberPhase → Nat
  | none => 1
  | some .inactive => 1
  | some (.reloading _) => 0
  | some .active => 0
  | some .unloading => 0

/-- Remaining stage count for reloading actors (component 2 of activation measure). -/
def reloadingStagesWeight : Option FiberPhase → Nat
  | some (.reloading rem) => rem
  | _ => 0

/-- Lexicographic activation measure over a fixed finite universe of resident + preallocated
drawn actors: `(count of absent/inactive actors, sum of remaining reloading stages)`. -/
def activationMeasure {Actor : Type} (actors : List Actor) (st : Actor → Option FiberPhase) :
    Nat × Nat :=
  ((actors.map (fun a => notStartedWeight (st a))).sum,
   (actors.map (fun a => reloadingStagesWeight (st a))).sum)

/-- Strict lexicographic ordering on `Nat × Nat`. -/
def lexLt (p q : Nat × Nat) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

/-- A single host activation transition (`quiesce-activate`, `registry.clj:416-437`):
- `:begin a`: `inactive → reloading (rem + 1)` (every compiled fiber has ≥ 1 stage)
- `:iter a` (guarded by `some? (:next (get program pc))`, i.e. `rem + 2 ≥ 2`):
  `reloading (rem + 2) → reloading (rem + 1)` (optionally instantiating child `c : none → inactive`)
- `:finish a` (guarded by `nil? (:next (get program pc))`, i.e. last stage `rem = 1`):
  `reloading 1 → active` (optionally instantiating child `c : none → inactive`) -/
inductive ActivateStep {Actor : Type} (st st' : Actor → Option FiberPhase) (a : Actor) : Prop
  | begin {rem} (h : st a = some .inactive) (upd : st' a = some (.reloading (rem + 1)))
      (other : ∀ b, b ≠ a → st' b = st b)
  | iter {rem} (h : st a = some (.reloading (rem + 2))) (upd : st' a = some (.reloading (rem + 1)))
      (other : ∀ b, b ≠ a → st' b = st b)
  | iterInstantiate {rem} {c : Actor} (hne : c ≠ a)
      (h : st a = some (.reloading (rem + 2))) (upd : st' a = some (.reloading (rem + 1)))
      (hc : st c = none) (updc : st' c = some .inactive)
      (other : ∀ b, b ≠ a → b ≠ c → st' b = st b)
  | finish (h : st a = some (.reloading 1)) (upd : st' a = some .active)
      (other : ∀ b, b ≠ a → st' b = st b)
  | finishInstantiate {c : Actor} (hne : c ≠ a)
      (h : st a = some (.reloading 1)) (upd : st' a = some .active)
      (hc : st c = none) (updc : st' c = some .inactive)
      (other : ∀ b, b ≠ a → b ≠ c → st' b = st b)

/-- Invariant: every `:reloading` fiber has strictly positive remaining stage count (`rem ≥ 1`). -/
def ReloadingPos {Actor : Type} (st : Actor → Option FiberPhase) : Prop :=
  ∀ a rem, st a = some (.reloading rem) → 0 < rem

/-- Every `ActivateStep` preserves `ReloadingPos` (excluding stuck `reloading 0` states). -/
theorem activateStep_preserves_reloadingPos {Actor : Type}
    {st st' : Actor → Option FiberPhase} {a : Actor}
    (hpos : ReloadingPos st) (step : ActivateStep st st' a) : ReloadingPos st' := by
  intro b rem hb
  cases step with
  | begin _ upd other =>
    by_cases eq : b = a
    · subst eq; rw [upd] at hb; cases hb; omega
    · rw [other b eq] at hb; exact hpos b rem hb
  | iter _ upd other =>
    by_cases eq : b = a
    · subst eq; rw [upd] at hb; cases hb; omega
    · rw [other b eq] at hb; exact hpos b rem hb
  | @iterInstantiate _ c _ _ upd _ updc other =>
    by_cases eqa : b = a
    · subst eqa; rw [upd] at hb; cases hb; omega
    · by_cases eqc : b = c
      · subst eqc; rw [updc] at hb; cases hb
      · rw [other b eqa eqc] at hb; exact hpos b rem hb
  | finish _ upd other =>
    by_cases eq : b = a
    · subst eq; rw [upd] at hb; cases hb
    · rw [other b eq] at hb; exact hpos b rem hb
  | @finishInstantiate c _ _ upd _ updc other =>
    by_cases eqa : b = a
    · subst eqa; rw [upd] at hb; cases hb
    · by_cases eqc : b = c
      · subst eqc; rw [updc] at hb; cases hb
      · rw [other b eqa eqc] at hb; exact hpos b rem hb

/-- Progress for `:reloading` fibers: under `ReloadingPos`, EVERY `:reloading` fiber has an
enabled `ActivateStep` (`finish` at `rem = 1`, `iter` at `rem ≥ 2`) and can never stall. -/
theorem reloading_cannot_stall {Actor : Type} [DecidableEq Actor]
    {st : Actor → Option FiberPhase} (hpos : ReloadingPos st)
    {a : Actor} {rem : Nat} (h : st a = some (.reloading rem)) :
    ∃ st', ActivateStep st st' a := by
  have hgt : 0 < rem := hpos a rem h
  match rem with
  | 0 => omega
  | 1 =>
    refine ⟨fun b => if b = a then some .active else st b,
            .finish h (by simp) (fun b hb => by simp [hb])⟩
  | k + 2 =>
    refine ⟨fun b => if b = a then some (.reloading (k + 1)) else st b,
            .iter h (by simp) (fun b hb => by simp [hb])⟩

/-- At any `ActivateStep` normal form satisfying `ReloadingPos`, NO fiber can remain in
`:reloading` (derived constructively from `reloading_cannot_stall`, not assumed). -/
theorem no_reloading_at_activate_normal_form {Actor : Type} [DecidableEq Actor]
    {st : Actor → Option FiberPhase} (hpos : ReloadingPos st)
    (normal : ∀ a st', ¬ ActivateStep st st' a) :
    ∀ a rem, st a ≠ some (.reloading rem) := by
  intro a rem h
  obtain ⟨st', step⟩ := reloading_cannot_stall hpos h
  exact normal a st' step

private theorem sum_map_eq_of_pointwise {α : Type} {f g : α → Nat} {xs : List α}
    (heq : ∀ x ∈ xs, g x = f x) : (xs.map g).sum = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, heq y (.head ys), ih (fun z hz => heq z (.tail y hz))]

/-- Every activation step strictly decreases the lexicographic `activationMeasure`,
including `:instantiate` steps that bring a fresh child from `none` to `some .inactive`
without increasing component 1! -/
theorem activateStep_decreases {Actor : Type} {actors : List Actor}
    {st st' : Actor → Option FiberPhase} {a : Actor}
    (ha : a ∈ actors) (step : ActivateStep st st' a) :
    lexLt (activationMeasure actors st') (activationMeasure actors st) := by
  unfold lexLt activationMeasure
  cases step with
  | begin h upd other =>
    left
    apply sum_map_lt_of_pointwise
    · intro x _
      by_cases eq : x = a
      · subst eq; simp [h, upd, notStartedWeight]
      · rw [other x eq]; exact Nat.le_refl _
    · exact ⟨a, ha, by simp [h, upd, notStartedWeight]⟩
  | iter h upd other =>
    right
    constructor
    · apply sum_map_eq_of_pointwise
      intro x _
      by_cases eq : x = a
      · subst eq; simp [h, upd, notStartedWeight]
      · rw [other x eq]
    · apply sum_map_lt_of_pointwise
      · intro x _
        by_cases eq : x = a
        · subst eq; simp [h, upd, reloadingStagesWeight]
        · rw [other x eq]; exact Nat.le_refl _
      · exact ⟨a, ha, by simp [h, upd, reloadingStagesWeight]⟩
  | @iterInstantiate _ c hne h upd hc updc other =>
    right
    constructor
    · apply sum_map_eq_of_pointwise
      intro x _
      by_cases eqa : x = a
      · subst eqa; simp [h, upd, notStartedWeight]
      · by_cases eqc : x = c
        · subst eqc; simp [hc, updc, notStartedWeight]
        · rw [other x eqa eqc]
    · apply sum_map_lt_of_pointwise
      · intro x _
        by_cases eqa : x = a
        · subst eqa; simp [h, upd, reloadingStagesWeight]
        · by_cases eqc : x = c
          · subst eqc; simp [hc, updc, reloadingStagesWeight]
          · rw [other x eqa eqc]; exact Nat.le_refl _
      · exact ⟨a, ha, by simp [h, upd, reloadingStagesWeight]⟩
  | finish h upd other =>
    right
    constructor
    · apply sum_map_eq_of_pointwise
      intro x _
      by_cases eq : x = a
      · subst eq; simp [h, upd, notStartedWeight]
      · rw [other x eq]
    · apply sum_map_lt_of_pointwise
      · intro x _
        by_cases eq : x = a
        · subst eq; simp [h, upd, reloadingStagesWeight]
        · rw [other x eq]; exact Nat.le_refl _
      · exact ⟨a, ha, by simp [h, upd, reloadingStagesWeight]⟩
  | @finishInstantiate c hne h upd hc updc other =>
    right
    constructor
    · apply sum_map_eq_of_pointwise
      intro x _
      by_cases eqa : x = a
      · subst eqa; simp [h, upd, notStartedWeight]
      · by_cases eqc : x = c
        · subst eqc; simp [hc, updc, notStartedWeight]
        · rw [other x eqa eqc]
    · apply sum_map_lt_of_pointwise
      · intro x _
        by_cases eqa : x = a
        · subst eqa; simp [h, upd, reloadingStagesWeight]
        · by_cases eqc : x = c
          · subst eqc; simp [hc, updc, reloadingStagesWeight]
          · rw [other x eqa eqc]; exact Nat.le_refl _
      · exact ⟨a, ha, by simp [h, upd, reloadingStagesWeight]⟩

/-! ### 3. Quiescence Postconditions & `:active-providers` Exactness -/

/-- Child fiber template attached to an `:instantiate` stage (`:install` or declarative
`:children` in `cordis.registry`, which are 1-level deep and contain no nested
`:instantiate` stages). -/
structure ChildRowSpec (Key : Type) where
  requires : List Key
  provides : List Key
  compiledStages : List (StageOp Key)
  deriving DecidableEq, Repr

/-- Well-formedness of a compiled child template: non-empty stage list, every declared
provision emitted as `.provide k`, and no nested `:instantiate` stages. -/
def ChildRowSpec.wf {Key : Type} (c : ChildRowSpec Key) : Prop :=
  c.compiledStages ≠ [] ∧
  (∀ k ∈ c.provides, StageOp.provide k ∈ c.compiledStages) ∧
  (∀ st ∈ c.compiledStages, st.isInstantiate = false)

/-- Abstract published cut model for verifying quiescence postconditions, compiled
stage execution, child instantiation templates, and the `:active-providers` index
(`registry.clj:166-198`). -/
structure FiberRow (Key Val : Type) where
  phase : FiberPhase
  retired : Bool
  requires : List Key
  provides : List Key
  table : Key → Option Val
  compiledStages : List (StageOp Key) := []
  pendingStages : List (StageOp Key) := []
  childTemplate : StageOp Key → Option (ChildRowSpec Key) := fun _ => none

/-- Materialize an inactive, non-retired child `FiberRow` directly from its `ChildRowSpec`. -/
def ChildRowSpec.toFiberRow {Key Val : Type} (c : ChildRowSpec Key) : FiberRow Key Val :=
  { phase := .inactive
    retired := false
    requires := c.requires
    provides := c.provides
    table := fun _ => none
    compiledStages := c.compiledStages
    pendingStages := []
    childTemplate := fun _ => none }

/-- A cut is quiet (postcondition of `quiesce-teardown` followed by `quiesce-activate`) when:
1. No fiber is `:reloading`, `:unloading`, or `:retired`.
2. Every `:active` fiber satisfies `TotalProvision` (every declared provision is bound in its table)
   and has all its `:requires` satisfied by some `:active` provider.
3. Maximality: no `:inactive` fiber has all its `:requires` satisfied by `:active` providers. -/
structure QuietCut {Actor Key Val : Type} (fibers : Actor → Option (FiberRow Key Val)) : Prop where
  noTransient : ∀ a row, fibers a = some row →
    row.retired = false ∧ (row.phase = .active ∨ row.phase = .inactive)
  totalProvision : ∀ a row, fibers a = some row → row.phase = .active →
    ∀ k ∈ row.provides, (row.table k).isSome
  activeSatisfied : ∀ a row, fibers a = some row → row.phase = .active →
    ∀ k ∈ row.requires, ∃ p prow, fibers p = some prow ∧ prow.phase = .active ∧ (prow.table k).isSome
  maximal : ∀ a row, fibers a = some row → row.phase = .inactive →
    ∃ k ∈ row.requires, ∀ p prow, fibers p = some prow → prow.phase = .active → prow.table k = none

/-- Disjoint active bindings across distinct active fibers (guaranteed by `WellFormed.Disjoint`
from `CordisClojure.branchRun_invariants`). -/
def DisjointActiveTables {Actor Key Val : Type}
    (fibers : Actor → Option (FiberRow Key Val)) : Prop :=
  ∀ a₁ a₂ r₁ r₂ k,
    fibers a₁ = some r₁ → r₁.phase = .active → (r₁.table k).isSome →
    fibers a₂ = some r₂ → r₂.phase = .active → (r₂.table k).isSome →
    a₁ = a₂

/-- Specification of the published `:active-providers` index (`active-providers` in `registry.clj`). -/
def ActiveProvidersIndex {Actor Key Val : Type}
    (fibers : Actor → Option (FiberRow Key Val))
    (idx : Key → Option Actor) : Prop :=
  ∀ k a, idx k = some a ↔ ∃ row, fibers a = some row ∧ row.phase = .active ∧ (row.table k).isSome

/-- O(1) indexed slot lookup (`find-active-slot` in `registry.clj:192-198`). -/
def findActiveSlot {Actor Key Val : Type}
    (fibers : Actor → Option (FiberRow Key Val))
    (idx : Key → Option Actor) (k : Key) : Option (Actor × Val) :=
  match idx k with
  | none => none
  | some a =>
    match fibers a with
    | none => none
    | some row =>
      match row.table k with
      | none => none
      | some v => some (a, v)

/-- Lookup a fiber in a finite association list of resident actors. -/
def lookupFiber {Actor Key Val : Type} [DecidableEq Actor]
    (fibers : List (Actor × FiberRow Key Val)) (a : Actor) : Option (FiberRow Key Val) :=
  (fibers.find? (fun p => p.1 == a)).map Prod.snd

/-- Precomputed `:active-providers` publication map built once at quiescence via a single
fold over resident fibers (matching `reduce-kv` in `cordis.registry/active-providers`). -/
def buildActiveProvidersMap {Actor Key Val : Type}
    (fibers : List (Actor × FiberRow Key Val))
    (tableKeys : FiberRow Key Val → List Key) : List (Key × Actor) :=
  fibers.foldl (fun acc p =>
    if p.2.phase == .active then
      (tableKeys p.2).foldl (fun m k => (k, p.1) :: m) acc
    else acc) []

/-- Lookup an active provider in the precomputed `:active-providers` map. -/
def lookupActiveProvider {Actor Key : Type} [DecidableEq Key]
    (idx : List (Key × Actor)) (k : Key) : Option Actor :=
  (idx.find? (fun p => p.1 == k)).map Prod.snd

private theorem mem_foldl_cons_keys {Actor Key : Type} (ks : List Key) (a : Actor)
    (acc : List (Key × Actor)) (p : Key × Actor) :
    p ∈ ks.foldl (fun m k => (k, a) :: m) acc ↔ (p.1 ∈ ks ∧ p.2 = a) ∨ p ∈ acc := by
  induction ks generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · exact .inl ⟨.inr h1, h2⟩
      · rcases h with rfl | hacc
        · exact .inl ⟨.inl rfl, rfl⟩
        · exact .inr hacc
    · rintro (⟨rfl | h1, h2⟩ | hacc)
      · right; left; cases p; simp at h2; subst h2; rfl
      · exact .inl ⟨h1, h2⟩
      · exact .inr (.inr hacc)

private theorem mem_buildActiveProvidersMap_iff {Actor Key Val : Type}
    (fibers : List (Actor × FiberRow Key Val))
    (tableKeys : FiberRow Key Val → List Key)
    (p : Key × Actor) :
    p ∈ buildActiveProvidersMap fibers tableKeys ↔
      ∃ row, (p.2, row) ∈ fibers ∧ row.phase = .active ∧ p.1 ∈ tableKeys row := by
  unfold buildActiveProvidersMap
  suffices h : ∀ (fs : List (Actor × FiberRow Key Val)) (acc : List (Key × Actor)),
      p ∈ fs.foldl (fun acc q =>
        if q.2.phase == .active then (tableKeys q.2).foldl (fun m k => (k, q.1) :: m) acc
        else acc) acc ↔
      (∃ row, (p.2, row) ∈ fs ∧ row.phase = .active ∧ p.1 ∈ tableKeys row) ∨ p ∈ acc by
    simpa using h fibers []
  intro fs
  induction fs with
  | nil => intro acc; simp
  | cons q qs ih =>
    intro acc
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hact : q.2.phase = .active
    · have hbeq : (q.2.phase == .active) = true := beq_iff_eq.mpr hact
      simp only [hbeq, ↓reduceIte, mem_foldl_cons_keys]
      constructor
      · rintro (⟨row, hmem, ha, hk⟩ | ⟨hk, heq⟩ | hacc)
        · exact .inl ⟨row, .inr hmem, ha, hk⟩
        · exact .inl ⟨q.2, .inl (by cases q; simp at heq ⊢; exact heq), hact, hk⟩
        · exact .inr hacc
      · rintro (⟨row, hmem | hmem, ha, hk⟩ | hacc)
        · right; left
          cases q
          simp only [Prod.mk.injEq] at hmem
          obtain ⟨h1, h2⟩ := hmem
          subst h1; subst h2
          exact ⟨hk, rfl⟩
        · exact .inl ⟨row, hmem, ha, hk⟩
        · exact .inr (.inr hacc)
    · have hbeq : (q.2.phase == .active) = false := beq_false_of_ne hact
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (⟨row, hmem, ha, hk⟩ | hacc)
        · exact .inl ⟨row, .inr hmem, ha, hk⟩
        · exact .inr hacc
      · rintro (⟨row, hmem | hmem, ha, hk⟩ | hacc)
        · cases q
          simp only [Prod.mk.injEq] at hmem
          obtain ⟨_, h2⟩ := hmem
          subst h2
          exact False.elim (hact ha)
        · exact .inl ⟨row, hmem, ha, hk⟩
        · exact .inr hacc

private theorem lookupFiber_some_iff {Actor Key Val : Type} [DecidableEq Actor]
    {fibers : List (Actor × FiberRow Key Val)}
    (nodup : fibers.Pairwise (fun p q => p.1 ≠ q.1))
    {a : Actor} {row : FiberRow Key Val} :
    lookupFiber fibers a = some row ↔ (a, row) ∈ fibers := by
  induction fibers with
  | nil => simp [lookupFiber]
  | cons p ps ih =>
    rw [List.pairwise_cons] at nodup
    rcases p with ⟨a0, r0⟩
    unfold lookupFiber
    by_cases eq : a0 = a
    · subst eq
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq, List.mem_cons,
                 Prod.mk.injEq, true_and]
      constructor
      · intro h; left; exact h.symm
      · rintro (rfl | hmem)
        · rfl
        · exact False.elim (nodup.1 (a0, row) hmem rfl)
    · have hne : (a0 == a) = false := beq_false_of_ne eq
      simp only [List.find?_cons, hne, List.mem_cons, Prod.mk.injEq]
      rw [show (List.find? (fun p : Actor × FiberRow Key Val => p.1 == a) ps).map Prod.snd =
              lookupFiber ps a from rfl, ih nodup.2]
      constructor
      · intro h; right; exact h
      · rintro (⟨h1, _⟩ | h)
        · exact False.elim (eq h1.symm)
        · exact h

/-- Constructive proof that the single-pass folded `buildActiveProvidersMap` satisfies
`ActiveProvidersIndex` whenever active tables are pairwise disjoint, actor entries are
distinct, and `tableKeys` enumerates the bound keys of every resident row in `fibers`. -/
theorem buildActiveProvidersMap_spec {Actor Key Val : Type} [DecidableEq Actor] [DecidableEq Key]
    {fibers : List (Actor × FiberRow Key Val)}
    {tableKeys : FiberRow Key Val → List Key}
    (keysExact : ∀ a row, (a, row) ∈ fibers → ∀ k, k ∈ tableKeys row ↔ (row.table k).isSome)
    (nodup : fibers.Pairwise (fun p q => p.1 ≠ q.1))
    (disj : DisjointActiveTables (lookupFiber fibers)) :
    ActiveProvidersIndex (lookupFiber fibers)
      (lookupActiveProvider (buildActiveProvidersMap fibers tableKeys)) := by
  intro k a
  constructor
  · intro h
    unfold lookupActiveProvider at h
    cases hf : (buildActiveProvidersMap fibers tableKeys).find? (fun p => p.1 == k) with
    | none => simp [hf] at h
    | some p =>
      rw [hf] at h
      have ha : p.2 = a := Option.some.inj h
      have hmem := List.mem_of_find?_eq_some hf
      have hk : p.1 = k := beq_iff_eq.mp (List.find?_some (p := fun q : Key × Actor => q.1 == k) hf)
      obtain ⟨row, hrf, hact, htk⟩ := (mem_buildActiveProvidersMap_iff fibers tableKeys p).mp hmem
      rw [ha] at hrf
      rw [hk] at htk
      exact ⟨row, (lookupFiber_some_iff nodup).mpr hrf, hact, (keysExact a row hrf k).mp htk⟩
  · rintro ⟨row, hfa, hact, htab⟩
    have hmemF : (a, row) ∈ fibers := (lookupFiber_some_iff nodup).mp hfa
    have hmemMap : (k, a) ∈ buildActiveProvidersMap fibers tableKeys :=
      (mem_buildActiveProvidersMap_iff fibers tableKeys (k, a)).mpr
        ⟨row, hmemF, hact, (keysExact a row hmemF k).mpr htab⟩
    unfold lookupActiveProvider
    cases hf : (buildActiveProvidersMap fibers tableKeys).find? (fun p => p.1 == k) with
    | none =>
      have hnone := List.find?_eq_none.mp hf (k, a) hmemMap
      simp at hnone
    | some p =>
      have hmemP := List.mem_of_find?_eq_some hf
      have hk : p.1 = k := beq_iff_eq.mp (List.find?_some (p := fun q : Key × Actor => q.1 == k) hf)
      obtain ⟨row', hrf', hact', htk'⟩ := (mem_buildActiveProvidersMap_iff fibers tableKeys p).mp hmemP
      rw [hk] at htk'
      have hfa' : lookupFiber fibers p.2 = some row' := (lookupFiber_some_iff nodup).mpr hrf'
      have heq : p.2 = a :=
        disj p.2 a row' row k hfa' hact' ((keysExact p.2 row' hrf' k).mp htk') hfa hact htab
      simp [heq]

/-- Other-fiber preservation across a kernel landing (`:iter` / `:finish`): an `:operate`
landing may update an active provider's slot value in place, while preserving every
non-acting fiber's existence, phase, retirement flag, requirements, provisions, compiled
and pending stage lists, child templates, and set of bound keys (`cordis.core/step`). -/
def PreservesOtherRow {Key Val : Type} (r₁ r₂ : Option (FiberRow Key Val)) : Prop :=
  match r₁, r₂ with
  | none, none => True
  | some a, some b =>
    b.phase = a.phase ∧
    b.retired = a.retired ∧
    b.requires = a.requires ∧
    b.provides = a.provides ∧
    b.compiledStages = a.compiledStages ∧
    b.pendingStages = a.pendingStages ∧
    b.childTemplate = a.childTemplate ∧
    ∀ k, (b.table k).isSome = (a.table k).isSome
  | _, _ => False

private theorem preservesOtherRow_refl {Key Val : Type} (r : Option (FiberRow Key Val)) :
    PreservesOtherRow r r := by
  cases r with
  | none => trivial
  | some a => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

private theorem preservesOtherRow_phase {Key Val : Type} {r₁ r₂ : Option (FiberRow Key Val)}
    (h : PreservesOtherRow r₁ r₂) : r₂.map FiberRow.phase = r₁.map FiberRow.phase := by
  cases r₁ <;> cases r₂ <;> simp [PreservesOtherRow] at h ⊢
  exact h.1

/-- Readiness predicate matching `quiesce-activate` (`registry.clj:430-433`): an inactive,
non-retired fiber is ready to `:begin` iff every required key is bound by an `:active` fiber. -/
def ReadyToBegin {Actor Key Val : Type}
    (fibers : Actor → Option (FiberRow Key Val)) (row : FiberRow Key Val) : Prop :=
  row.phase = .inactive ∧ row.retired = false ∧
    ∀ k ∈ row.requires, ∃ p prow, fibers p = some prow ∧ prow.phase = .active ∧ (prow.table k).isSome

/-- Well-formedness of a fiber's compiled stage sequence and child templates (discharged
directly by `Compiler.compileFiberStages_ne_nil` and `Compiler.provide_mem_compileFiberStages`). -/
def CompiledStagesWF {Key Val : Type} (row : FiberRow Key Val) : Prop :=
  row.compiledStages ≠ [] ∧
  (∀ k ∈ row.provides, StageOp.provide k ∈ row.compiledStages) ∧
  (∀ st ∈ row.compiledStages, st.isInstantiate = true →
    ∃ cspec, row.childTemplate st = some cspec ∧ cspec.wf)

private theorem childRowSpec_toFiberRow_wf {Key Val : Type} {c : ChildRowSpec Key}
    (hwf : c.wf) : CompiledStagesWF (c.toFiberRow (Val := Val)) := by
  refine ⟨hwf.1, hwf.2.1, fun st hst hinst => ?_⟩
  simp [hwf.2.2 st hst] at hinst

/-- Cut-level activation transition executing compiled stages along a successful
`quiesce-activate` trace (`registry.clj:416-437`; a declined `:operate` on an
`:unmodifiable` slot aborts and rolls back before quiescence per
`Slot.layerOp_unmodifiable_declines` and `Lifecycle.rollback_on_error`):
- `:begin` is guarded by `ReadyToBegin` and loads `row.compiledStages` (non-empty) into
  `pendingStages` with an initially empty table.
- Plain `:iter` / `:finish` require `st.isInstantiate = false` (cannot skip compiled
  children!), while `:iterInstantiate` / `:finishInstantiate` require
  `st.isInstantiate = true` and MUST spawn the exact `cspec.toFiberRow` bound by
  `row.childTemplate st = some cspec` (cannot substitute a different child!).
- `:finish` carries NO `providesBound` assumption: `TotalProvision` is derived directly
  from executing the compiled `:provide` stages. -/
inductive CutActivateStep {Actor Key Val : Type} [DecidableEq Key]
    (fibers fibers' : Actor → Option (FiberRow Key Val)) (a : Actor) : Prop
  | begin {row rem} (ha : fibers a = some row) (ready : ReadyToBegin fibers row)
      (hlen : row.compiledStages.length = rem + 1)
      (upd : fibers' a = some { row with
        phase := .reloading (rem + 1)
        table := fun _ => none
        pendingStages := row.compiledStages })
      (other : ∀ b, b ≠ a → fibers' b = fibers b)
  | iter {row rem st rest} (v : Val)
      (ha : fibers a = some row) (hp : row.phase = .reloading (rem + 2))
      (hpend : row.pendingStages = st :: rest) (hlen : rest.length = rem + 1)
      (hnonInst : st.isInstantiate = false)
      (upd : fibers' a = some { row with
        phase := .reloading (rem + 1)
        table := execStageTable row.table v st
        pendingStages := rest })
      (other : ∀ b, b ≠ a → PreservesOtherRow (fibers b) (fibers' b))
  | iterInstantiate {row rem st rest cspec} {c : Actor} (v : Val) (hne : c ≠ a)
      (ha : fibers a = some row) (hp : row.phase = .reloading (rem + 2))
      (hpend : row.pendingStages = st :: rest) (hlen : rest.length = rem + 1)
      (hinst : st.isInstantiate = true)
      (hspec : row.childTemplate st = some cspec)
      (upd : fibers' a = some { row with
        phase := .reloading (rem + 1)
        table := execStageTable row.table v st
        pendingStages := rest })
      (hc : fibers c = none)
      (updc : fibers' c = some cspec.toFiberRow)
      (other : ∀ b, b ≠ a → b ≠ c → PreservesOtherRow (fibers b) (fibers' b))
  | finish {row st} (v : Val)
      (ha : fibers a = some row) (hp : row.phase = .reloading 1)
      (hpend : row.pendingStages = [st])
      (hnonInst : st.isInstantiate = false)
      (upd : fibers' a = some { row with
        phase := .active
        table := execStageTable row.table v st
        pendingStages := [] })
      (other : ∀ b, b ≠ a → PreservesOtherRow (fibers b) (fibers' b))
  | finishInstantiate {row st cspec} {c : Actor} (v : Val) (hne : c ≠ a)
      (ha : fibers a = some row) (hp : row.phase = .reloading 1)
      (hpend : row.pendingStages = [st])
      (hinst : st.isInstantiate = true)
      (hspec : row.childTemplate st = some cspec)
      (upd : fibers' a = some { row with
        phase := .active
        table := execStageTable row.table v st
        pendingStages := [] })
      (hc : fibers c = none)
      (updc : fibers' c = some cspec.toFiberRow)
      (other : ∀ b, b ≠ a → b ≠ c → PreservesOtherRow (fibers b) (fibers' b))

/-- Every `CutActivateStep` (including `:operate` landings mutating target providers)
induces a phase-level `ActivateStep` and strictly decreases `activationMeasure`. -/
theorem cutActivateStep_decreases {Actor Key Val : Type} [DecidableEq Key] {actors : List Actor}
    {fibers fibers' : Actor → Option (FiberRow Key Val)} {a : Actor}
    (ha : a ∈ actors) (step : CutActivateStep fibers fibers' a) :
    lexLt (activationMeasure actors (fun x => (fibers' x).map FiberRow.phase))
          (activationMeasure actors (fun x => (fibers x).map FiberRow.phase)) := by
  apply activateStep_decreases ha
  cases step with
  | @begin _ rem hf ready _ upd other =>
    exact .begin (rem := rem) (by simp [hf, ready.1]) (by simp [upd]) (fun b hb => by simp [other b hb])
  | @iter _ rem _ _ _ hf hp _ _ _ upd other =>
    exact .iter (rem := rem) (by simp [hf, hp]) (by simp [upd])
      (fun b hb => preservesOtherRow_phase (other b hb))
  | @iterInstantiate _ rem _ _ _ _ _ hne hf hp _ _ _ _ upd hc updc other =>
    exact .iterInstantiate (rem := rem) hne (by simp [hf, hp]) (by simp [upd]) (by simp [hc])
      (by simp [updc, ChildRowSpec.toFiberRow]) (fun b hba hbc => preservesOtherRow_phase (other b hba hbc))
  | finish _ hf hp _ _ upd other =>
    exact .finish (by simp [hf, hp]) (by simp [upd])
      (fun b hb => preservesOtherRow_phase (other b hb))
  | finishInstantiate _ hne hf hp _ _ _ upd hc updc other =>
    exact .finishInstantiate hne (by simp [hf, hp]) (by simp [upd]) (by simp [hc])
      (by simp [updc, ChildRowSpec.toFiberRow]) (fun b hba hbc => preservesOtherRow_phase (other b hba hbc))

/-- Loop invariant maintained throughout `quiesce-activate`:
1. Every resident fiber carries a well-formed compiled stage list & child templates (`CompiledStagesWF`).
2. Every `:reloading rem` fiber has `0 < rem`, `pendingStages.length = rem`, every pending
   stage is from `compiledStages`, and every declared provision is either already bound in
   `table` or still in `pendingStages`.
3. No fiber is `:retired` or `:unloading`.
4. Every `:active` fiber binds all its declared `:provides` (`TotalProvision`, proved on
   `:finish` by executing the remaining compiled stages!).
5. Every `:active` or `:reloading` fiber has all its `:requires` satisfied by `:active`
   providers. -/
structure ActivateInv {Actor Key Val : Type} (fibers : Actor → Option (FiberRow Key Val)) : Prop where
  compiledWF : ∀ a row, fibers a = some row → CompiledStagesWF row
  reloadingStages : ∀ a row rem, fibers a = some row → row.phase = .reloading rem →
    0 < rem ∧ row.pendingStages.length = rem ∧
      (∀ st ∈ row.pendingStages, st ∈ row.compiledStages) ∧
      ∀ k ∈ row.provides, (row.table k).isSome ∨ StageOp.provide k ∈ row.pendingStages
  noRetired : ∀ a row, fibers a = some row → row.retired = false
  noUnloading : ∀ a row, fibers a = some row → row.phase ≠ .unloading
  totalProvision : ∀ a row, fibers a = some row → row.phase = .active →
    ∀ k ∈ row.provides, (row.table k).isSome
  committedSatisfied : ∀ a row, fibers a = some row →
    (row.phase = .active ∨ ∃ rem, row.phase = .reloading rem) →
    ∀ k ∈ row.requires, ∃ p prow, fibers p = some prow ∧ prow.phase = .active ∧ (prow.table k).isSome

private theorem active_provider_preserved {Actor Key Val : Type}
    {fibers fibers' : Actor → Option (FiberRow Key Val)} {a : Actor}
    (notActiveA : ∀ row, fibers a = some row → row.phase ≠ .active)
    (pres : ∀ b, b ≠ a → PreservesOtherRow (fibers b) (fibers' b))
    {p : Actor} {prow : FiberRow Key Val} {k : Key}
    (hp : fibers p = some prow) (hact : prow.phase = .active) (htab : (prow.table k).isSome) :
    ∃ prow', fibers' p = some prow' ∧ prow'.phase = .active ∧ (prow'.table k).isSome := by
  have hne : p ≠ a := fun eq => notActiveA prow (eq ▸ hp) hact
  have hpr := pres p hne
  cases hp' : fibers' p with
  | none => simp [PreservesOtherRow, hp, hp'] at hpr
  | some prow' =>
    simp only [PreservesOtherRow, hp, hp'] at hpr
    exact ⟨prow', rfl, hpr.1.trans hact, (hpr.2.2.2.2.2.2.2 k).trans htab⟩

private theorem active_provider_preserved_two {Actor Key Val : Type}
    {fibers fibers' : Actor → Option (FiberRow Key Val)} {a c : Actor}
    (notActiveA : ∀ row, fibers a = some row → row.phase ≠ .active)
    (hcNone : fibers c = none)
    (pres : ∀ b, b ≠ a → b ≠ c → PreservesOtherRow (fibers b) (fibers' b))
    {p : Actor} {prow : FiberRow Key Val} {k : Key}
    (hp : fibers p = some prow) (hact : prow.phase = .active) (htab : (prow.table k).isSome) :
    ∃ prow', fibers' p = some prow' ∧ prow'.phase = .active ∧ (prow'.table k).isSome := by
  have hnea : p ≠ a := fun eq => notActiveA prow (eq ▸ hp) hact
  have hnec : p ≠ c := fun eq => by rw [eq, hcNone] at hp; cases hp
  have hpr := pres p hnea hnec
  cases hp' : fibers' p with
  | none => simp [PreservesOtherRow, hp, hp'] at hpr
  | some prow' =>
    simp only [PreservesOtherRow, hp, hp'] at hpr
    exact ⟨prow', rfl, hpr.1.trans hact, (hpr.2.2.2.2.2.2.2 k).trans htab⟩

private theorem execStage_advances_provides {Key Val : Type} [DecidableEq Key]
    {tbl : Key → Option Val} {v : Val} {st : StageOp Key} {rest : List (StageOp Key)} {k : Key}
    (h : (tbl k).isSome ∨ StageOp.provide k ∈ st :: rest) :
    (execStageTable tbl v st k).isSome ∨ StageOp.provide k ∈ rest := by
  rcases h with hb | hmem
  · exact .inl (execStageTable_preserves_bound hb)
  · rcases List.mem_cons.mp hmem with rfl | hrest
    · exact .inl (execStageTable_provide_binds tbl v k)
    · exact .inr hrest

/-- Every `CutActivateStep` preserves `ActivateInv` — proving `TotalProvision` at `:finish`
directly by executing the compiled `:provide` stages and spawning the exact `ChildRowSpec`
bound by `childTemplate`. -/
theorem cutActivateStep_preserves_inv {Actor Key Val : Type} [DecidableEq Key]
    {fibers fibers' : Actor → Option (FiberRow Key Val)} {a : Actor}
    (inv : ActivateInv fibers) (step : CutActivateStep fibers fibers' a) :
    ActivateInv fibers' := by
  cases step with
  | @begin row rem ha ready hlen upd other =>
    have pres : ∀ b, b ≠ a → PreservesOtherRow (fibers b) (fibers' b) :=
      fun b hb => by rw [other b hb]; exact preservesOtherRow_refl _
    have notActA : ∀ r, fibers a = some r → r.phase ≠ .active := by
      intro r hr; rw [ha] at hr; cases hr; simp [ready.1]
    have hwfA := inv.compiledWF a row ha
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b r hb
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb; exact hwfA
      · rw [other b eq] at hb; exact inv.compiledWF b r hb
    · intro b r rem' hb hph
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb
        cases hph
        exact ⟨by omega, hlen, fun _ h => h, fun k hk => .inr (hwfA.2.1 k hk)⟩
      · rw [other b eq] at hb; exact inv.reloadingStages b r rem' hb hph
    · intro b r hb
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb; exact ready.2.1
      · rw [other b eq] at hb; exact inv.noRetired b r hb
    · intro b r hb
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb; simp
      · rw [other b eq] at hb; exact inv.noUnloading b r hb
    · intro b r hb hact k hk
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb; cases hact
      · rw [other b eq] at hb; exact inv.totalProvision b r hb hact k hk
    · intro b r hb hcomm k hk
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb
        obtain ⟨p, prow, hp, hact, htab⟩ := ready.2.2 k hk
        obtain ⟨prow', hp', hact', htab'⟩ := active_provider_preserved notActA pres hp hact htab
        exact ⟨p, prow', hp', hact', htab'⟩
      · rw [other b eq] at hb
        obtain ⟨p, prow, hp, hact, htab⟩ := inv.committedSatisfied b r hb hcomm k hk
        obtain ⟨prow', hp', hact', htab'⟩ := active_provider_preserved notActA pres hp hact htab
        exact ⟨p, prow', hp', hact', htab'⟩
  | @iter row rem st rest v ha hp hpend hlen _ upd other =>
    have notActA : ∀ r, fibers a = some r → r.phase ≠ .active := by
      intro r hr; rw [ha] at hr; cases hr; simp [hp]
    have hwfA := inv.compiledWF a row ha
    have hrelA := inv.reloadingStages a row (rem + 2) ha hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b r hb
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb; exact hwfA
      · have hpr := other b eq
        cases hb0 : fibers b with
        | none => simp [PreservesOtherRow, hb0, hb] at hpr
        | some r0 =>
          simp only [PreservesOtherRow, hb0, hb] at hpr
          have hwf0 := inv.compiledWF b r0 hb0
          exact ⟨hpr.2.2.2.2.1 ▸ hwf0.1,
                 fun k hk => hpr.2.2.2.2.1 ▸ hwf0.2.1 k (hpr.2.2.2.1 ▸ hk),
                 fun s hs hi => hpr.2.2.2.2.2.2.1 ▸ hwf0.2.2 s (hpr.2.2.2.2.1 ▸ hs) hi⟩
    · intro b r rem' hb hph
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb
        cases hph
        refine ⟨by omega, hlen, fun s hs => hrelA.2.2.1 s (hpend ▸ List.mem_cons_of_mem _ hs),
                fun k hk => execStage_advances_provides (hpend ▸ hrelA.2.2.2 k hk)⟩
      · have hpr := other b eq
        cases hb0 : fibers b with
        | none => simp [PreservesOtherRow, hb0, hb] at hpr
        | some r0 =>
          simp only [PreservesOtherRow, hb0, hb] at hpr
          have hrel0 := inv.reloadingStages b r0 rem' hb0 (hpr.1.symm.trans hph)
          refine ⟨hrel0.1, hpr.2.2.2.2.2.1 ▸ hrel0.2.1,
                  fun s hs => hpr.2.2.2.2.1 ▸ hrel0.2.2.1 s (hpr.2.2.2.2.2.1 ▸ hs),
                  fun k hk => ?_⟩
          rw [hpr.2.2.2.2.2.2.2 k, hpr.2.2.2.2.2.1]
          exact hrel0.2.2.2 k (hpr.2.2.2.1 ▸ hk)
    · intro b r hb
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb; exact inv.noRetired a row ha
      · have hpr := other b eq
        cases hb0 : fibers b with
        | none => simp [PreservesOtherRow, hb0, hb] at hpr
        | some r0 =>
          simp only [PreservesOtherRow, hb0, hb] at hpr
          exact hpr.2.1.trans (inv.noRetired b r0 hb0)
    · intro b r hb
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb; simp
      · have hpr := other b eq
        cases hb0 : fibers b with
        | none => simp [PreservesOtherRow, hb0, hb] at hpr
        | some r0 =>
          simp only [PreservesOtherRow, hb0, hb] at hpr
          rw [hpr.1]; exact inv.noUnloading b r0 hb0
    · intro b r hb hact k hk
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb; cases hact
      · have hpr := other b eq
        cases hb0 : fibers b with
        | none => simp [PreservesOtherRow, hb0, hb] at hpr
        | some r0 =>
          simp only [PreservesOtherRow, hb0, hb] at hpr
          rw [hpr.2.2.2.2.2.2.2 k]
          exact inv.totalProvision b r0 hb0 (hpr.1.symm.trans hact) k (hpr.2.2.2.1 ▸ hk)
    · intro b r hb hcomm k hk
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb
        obtain ⟨p, prow, hfp, hact, htab⟩ := inv.committedSatisfied a row ha (.inr ⟨rem + 2, hp⟩) k hk
        obtain ⟨prow', hp', hact', htab'⟩ := active_provider_preserved notActA other hfp hact htab
        exact ⟨p, prow', hp', hact', htab'⟩
      · have hpr := other b eq
        cases hb0 : fibers b with
        | none => simp [PreservesOtherRow, hb0, hb] at hpr
        | some r0 =>
          simp only [PreservesOtherRow, hb0, hb] at hpr
          have hcomm0 : r0.phase = .active ∨ ∃ r', r0.phase = .reloading r' := by
            simpa [hpr.1] using hcomm
          obtain ⟨p, prow, hfp, hact, htab⟩ :=
            inv.committedSatisfied b r0 hb0 hcomm0 k (hpr.2.2.1 ▸ hk)
          obtain ⟨prow', hp', hact', htab'⟩ := active_provider_preserved notActA other hfp hact htab
          exact ⟨p, prow', hp', hact', htab'⟩
  | @iterInstantiate row rem st rest cspec c v hne ha hp hpend hlen hinst hspec upd hc updc other =>
    have notActA : ∀ r, fibers a = some r → r.phase ≠ .active := by
      intro r hr; rw [ha] at hr; cases hr; simp [hp]
    have hwfA := inv.compiledWF a row ha
    have hrelA := inv.reloadingStages a row (rem + 2) ha hp
    have hstInComp : st ∈ row.compiledStages := hrelA.2.2.1 st (hpend ▸ List.mem_cons_self)
    have hcwf : cspec.wf := by
      obtain ⟨cs', hcs', hwf'⟩ := hwfA.2.2 st hstInComp hinst
      rw [hspec] at hcs'; cases hcs'; exact hwf'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b r hb
      by_cases eqa : b = a
      · subst b; rw [upd] at hb; cases hb; exact hwfA
      · by_cases eqc : b = c
        · subst b; rw [updc] at hb; cases hb; exact childRowSpec_toFiberRow_wf hcwf
        · have hpr := other b eqa eqc
          cases hb0 : fibers b with
          | none => simp [PreservesOtherRow, hb0, hb] at hpr
          | some r0 =>
            simp only [PreservesOtherRow, hb0, hb] at hpr
            have hwf0 := inv.compiledWF b r0 hb0
            exact ⟨hpr.2.2.2.2.1 ▸ hwf0.1,
                   fun k hk => hpr.2.2.2.2.1 ▸ hwf0.2.1 k (hpr.2.2.2.1 ▸ hk),
                   fun s hs hi => hpr.2.2.2.2.2.2.1 ▸ hwf0.2.2 s (hpr.2.2.2.2.1 ▸ hs) hi⟩
    · intro b r rem' hb hph
      by_cases eqa : b = a
      · subst b; rw [upd] at hb; cases hb
        cases hph
        refine ⟨by omega, hlen, fun s hs => hrelA.2.2.1 s (hpend ▸ List.mem_cons_of_mem _ hs),
                fun k hk => execStage_advances_provides (hpend ▸ hrelA.2.2.2 k hk)⟩
      · by_cases eqc : b = c
        · subst b; rw [updc] at hb; cases hb; simp [ChildRowSpec.toFiberRow] at hph
        · have hpr := other b eqa eqc
          cases hb0 : fibers b with
          | none => simp [PreservesOtherRow, hb0, hb] at hpr
          | some r0 =>
            simp only [PreservesOtherRow, hb0, hb] at hpr
            have hrel0 := inv.reloadingStages b r0 rem' hb0 (hpr.1.symm.trans hph)
            refine ⟨hrel0.1, hpr.2.2.2.2.2.1 ▸ hrel0.2.1,
                    fun s hs => hpr.2.2.2.2.1 ▸ hrel0.2.2.1 s (hpr.2.2.2.2.2.1 ▸ hs),
                    fun k hk => ?_⟩
            rw [hpr.2.2.2.2.2.2.2 k, hpr.2.2.2.2.2.1]
            exact hrel0.2.2.2 k (hpr.2.2.2.1 ▸ hk)
    · intro b r hb
      by_cases eqa : b = a
      · subst b; rw [upd] at hb; cases hb; exact inv.noRetired a row ha
      · by_cases eqc : b = c
        · subst b; rw [updc] at hb; cases hb; rfl
        · have hpr := other b eqa eqc
          cases hb0 : fibers b with
          | none => simp [PreservesOtherRow, hb0, hb] at hpr
          | some r0 =>
            simp only [PreservesOtherRow, hb0, hb] at hpr
            exact hpr.2.1.trans (inv.noRetired b r0 hb0)
    · intro b r hb
      by_cases eqa : b = a
      · subst b; rw [upd] at hb; cases hb; simp
      · by_cases eqc : b = c
        · subst b; rw [updc] at hb; cases hb; simp [ChildRowSpec.toFiberRow]
        · have hpr := other b eqa eqc
          cases hb0 : fibers b with
          | none => simp [PreservesOtherRow, hb0, hb] at hpr
          | some r0 =>
            simp only [PreservesOtherRow, hb0, hb] at hpr
            rw [hpr.1]; exact inv.noUnloading b r0 hb0
    · intro b r hb hact k hk
      by_cases eqa : b = a
      · subst b; rw [upd] at hb; cases hb; cases hact
      · by_cases eqc : b = c
        · subst b; rw [updc] at hb; cases hb; simp [ChildRowSpec.toFiberRow] at hact
        · have hpr := other b eqa eqc
          cases hb0 : fibers b with
          | none => simp [PreservesOtherRow, hb0, hb] at hpr
          | some r0 =>
            simp only [PreservesOtherRow, hb0, hb] at hpr
            rw [hpr.2.2.2.2.2.2.2 k]
            exact inv.totalProvision b r0 hb0 (hpr.1.symm.trans hact) k (hpr.2.2.2.1 ▸ hk)
    · intro b r hb hcomm k hk
      by_cases eqa : b = a
      · subst b; rw [upd] at hb; cases hb
        obtain ⟨p, prow, hfp, hact, htab⟩ := inv.committedSatisfied a row ha (.inr ⟨rem + 2, hp⟩) k hk
        obtain ⟨prow', hp', hact', htab'⟩ :=
          active_provider_preserved_two notActA hc other hfp hact htab
        exact ⟨p, prow', hp', hact', htab'⟩
      · by_cases eqc : b = c
        · subst b; rw [updc] at hb; cases hb
          rcases hcomm with h1 | ⟨_, h2⟩
          · simp [ChildRowSpec.toFiberRow] at h1
          · simp [ChildRowSpec.toFiberRow] at h2
        · have hpr := other b eqa eqc
          cases hb0 : fibers b with
          | none => simp [PreservesOtherRow, hb0, hb] at hpr
          | some r0 =>
            simp only [PreservesOtherRow, hb0, hb] at hpr
            have hcomm0 : r0.phase = .active ∨ ∃ r', r0.phase = .reloading r' := by
              simpa [hpr.1] using hcomm
            obtain ⟨p, prow, hfp, hact, htab⟩ :=
              inv.committedSatisfied b r0 hb0 hcomm0 k (hpr.2.2.1 ▸ hk)
            obtain ⟨prow', hp', hact', htab'⟩ :=
              active_provider_preserved_two notActA hc other hfp hact htab
            exact ⟨p, prow', hp', hact', htab'⟩
  | @finish row st v ha hp hpend _ upd other =>
    have notActA : ∀ r, fibers a = some r → r.phase ≠ .active := by
      intro r hr; rw [ha] at hr; cases hr; simp [hp]
    have hwfA := inv.compiledWF a row ha
    have hrelA := inv.reloadingStages a row 1 ha hp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b r hb
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb; exact hwfA
      · have hpr := other b eq
        cases hb0 : fibers b with
        | none => simp [PreservesOtherRow, hb0, hb] at hpr
        | some r0 =>
          simp only [PreservesOtherRow, hb0, hb] at hpr
          have hwf0 := inv.compiledWF b r0 hb0
          exact ⟨hpr.2.2.2.2.1 ▸ hwf0.1,
                 fun k hk => hpr.2.2.2.2.1 ▸ hwf0.2.1 k (hpr.2.2.2.1 ▸ hk),
                 fun s hs hi => hpr.2.2.2.2.2.2.1 ▸ hwf0.2.2 s (hpr.2.2.2.2.1 ▸ hs) hi⟩
    · intro b r rem' hb hph
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb; cases hph
      · have hpr := other b eq
        cases hb0 : fibers b with
        | none => simp [PreservesOtherRow, hb0, hb] at hpr
        | some r0 =>
          simp only [PreservesOtherRow, hb0, hb] at hpr
          have hrel0 := inv.reloadingStages b r0 rem' hb0 (hpr.1.symm.trans hph)
          refine ⟨hrel0.1, hpr.2.2.2.2.2.1 ▸ hrel0.2.1,
                  fun s hs => hpr.2.2.2.2.1 ▸ hrel0.2.2.1 s (hpr.2.2.2.2.2.1 ▸ hs),
                  fun k hk => ?_⟩
          rw [hpr.2.2.2.2.2.2.2 k, hpr.2.2.2.2.2.1]
          exact hrel0.2.2.2 k (hpr.2.2.2.1 ▸ hk)
    · intro b r hb
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb; exact inv.noRetired a row ha
      · have hpr := other b eq
        cases hb0 : fibers b with
        | none => simp [PreservesOtherRow, hb0, hb] at hpr
        | some r0 =>
          simp only [PreservesOtherRow, hb0, hb] at hpr
          exact hpr.2.1.trans (inv.noRetired b r0 hb0)
    · intro b r hb
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb; simp
      · have hpr := other b eq
        cases hb0 : fibers b with
        | none => simp [PreservesOtherRow, hb0, hb] at hpr
        | some r0 =>
          simp only [PreservesOtherRow, hb0, hb] at hpr
          rw [hpr.1]; exact inv.noUnloading b r0 hb0
    · intro b r hb hact k hk
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb
        rcases execStage_advances_provides (hpend ▸ hrelA.2.2.2 k hk) with hbound | hnil
        · exact hbound
        · cases hnil
      · have hpr := other b eq
        cases hb0 : fibers b with
        | none => simp [PreservesOtherRow, hb0, hb] at hpr
        | some r0 =>
          simp only [PreservesOtherRow, hb0, hb] at hpr
          rw [hpr.2.2.2.2.2.2.2 k]
          exact inv.totalProvision b r0 hb0 (hpr.1.symm.trans hact) k (hpr.2.2.2.1 ▸ hk)
    · intro b r hb hcomm k hk
      by_cases eq : b = a
      · subst b; rw [upd] at hb; cases hb
        obtain ⟨p, prow, hfp, hact, htab⟩ := inv.committedSatisfied a row ha (.inr ⟨1, hp⟩) k hk
        obtain ⟨prow', hp', hact', htab'⟩ := active_provider_preserved notActA other hfp hact htab
        exact ⟨p, prow', hp', hact', htab'⟩
      · have hpr := other b eq
        cases hb0 : fibers b with
        | none => simp [PreservesOtherRow, hb0, hb] at hpr
        | some r0 =>
          simp only [PreservesOtherRow, hb0, hb] at hpr
          have hcomm0 : r0.phase = .active ∨ ∃ r', r0.phase = .reloading r' := by
            simpa [hpr.1] using hcomm
          obtain ⟨p, prow, hfp, hact, htab⟩ :=
            inv.committedSatisfied b r0 hb0 hcomm0 k (hpr.2.2.1 ▸ hk)
          obtain ⟨prow', hp', hact', htab'⟩ := active_provider_preserved notActA other hfp hact htab
          exact ⟨p, prow', hp', hact', htab'⟩
  | @finishInstantiate row st cspec c v hne ha hp hpend hinst hspec upd hc updc other =>
    have notActA : ∀ r, fibers a = some r → r.phase ≠ .active := by
      intro r hr; rw [ha] at hr; cases hr; simp [hp]
    have hwfA := inv.compiledWF a row ha
    have hrelA := inv.reloadingStages a row 1 ha hp
    have hstInComp : st ∈ row.compiledStages := hrelA.2.2.1 st (hpend ▸ List.mem_cons_self)
    have hcwf : cspec.wf := by
      obtain ⟨cs', hcs', hwf'⟩ := hwfA.2.2 st hstInComp hinst
      rw [hspec] at hcs'; cases hcs'; exact hwf'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b r hb
      by_cases eqa : b = a
      · subst b; rw [upd] at hb; cases hb; exact hwfA
      · by_cases eqc : b = c
        · subst b; rw [updc] at hb; cases hb; exact childRowSpec_toFiberRow_wf hcwf
        · have hpr := other b eqa eqc
          cases hb0 : fibers b with
          | none => simp [PreservesOtherRow, hb0, hb] at hpr
          | some r0 =>
            simp only [PreservesOtherRow, hb0, hb] at hpr
            have hwf0 := inv.compiledWF b r0 hb0
            exact ⟨hpr.2.2.2.2.1 ▸ hwf0.1,
                   fun k hk => hpr.2.2.2.2.1 ▸ hwf0.2.1 k (hpr.2.2.2.1 ▸ hk),
                   fun s hs hi => hpr.2.2.2.2.2.2.1 ▸ hwf0.2.2 s (hpr.2.2.2.2.1 ▸ hs) hi⟩
    · intro b r rem' hb hph
      by_cases eqa : b = a
      · subst b; rw [upd] at hb; cases hb; cases hph
      · by_cases eqc : b = c
        · subst b; rw [updc] at hb; cases hb; simp [ChildRowSpec.toFiberRow] at hph
        · have hpr := other b eqa eqc
          cases hb0 : fibers b with
          | none => simp [PreservesOtherRow, hb0, hb] at hpr
          | some r0 =>
            simp only [PreservesOtherRow, hb0, hb] at hpr
            have hrel0 := inv.reloadingStages b r0 rem' hb0 (hpr.1.symm.trans hph)
            refine ⟨hrel0.1, hpr.2.2.2.2.2.1 ▸ hrel0.2.1,
                    fun s hs => hpr.2.2.2.2.1 ▸ hrel0.2.2.1 s (hpr.2.2.2.2.2.1 ▸ hs),
                    fun k hk => ?_⟩
            rw [hpr.2.2.2.2.2.2.2 k, hpr.2.2.2.2.2.1]
            exact hrel0.2.2.2 k (hpr.2.2.2.1 ▸ hk)
    · intro b r hb
      by_cases eqa : b = a
      · subst b; rw [upd] at hb; cases hb; exact inv.noRetired a row ha
      · by_cases eqc : b = c
        · subst b; rw [updc] at hb; cases hb; rfl
        · have hpr := other b eqa eqc
          cases hb0 : fibers b with
          | none => simp [PreservesOtherRow, hb0, hb] at hpr
          | some r0 =>
            simp only [PreservesOtherRow, hb0, hb] at hpr
            exact hpr.2.1.trans (inv.noRetired b r0 hb0)
    · intro b r hb
      by_cases eqa : b = a
      · subst b; rw [upd] at hb; cases hb; simp
      · by_cases eqc : b = c
        · subst b; rw [updc] at hb; cases hb; simp [ChildRowSpec.toFiberRow]
        · have hpr := other b eqa eqc
          cases hb0 : fibers b with
          | none => simp [PreservesOtherRow, hb0, hb] at hpr
          | some r0 =>
            simp only [PreservesOtherRow, hb0, hb] at hpr
            rw [hpr.1]; exact inv.noUnloading b r0 hb0
    · intro b r hb hact k hk
      by_cases eqa : b = a
      · subst b; rw [upd] at hb; cases hb
        rcases execStage_advances_provides (hpend ▸ hrelA.2.2.2 k hk) with hbound | hnil
        · exact hbound
        · cases hnil
      · by_cases eqc : b = c
        · subst b; rw [updc] at hb; cases hb; simp [ChildRowSpec.toFiberRow] at hact
        · have hpr := other b eqa eqc
          cases hb0 : fibers b with
          | none => simp [PreservesOtherRow, hb0, hb] at hpr
          | some r0 =>
            simp only [PreservesOtherRow, hb0, hb] at hpr
            rw [hpr.2.2.2.2.2.2.2 k]
            exact inv.totalProvision b r0 hb0 (hpr.1.symm.trans hact) k (hpr.2.2.2.1 ▸ hk)
    · intro b r hb hcomm k hk
      by_cases eqa : b = a
      · subst b; rw [upd] at hb; cases hb
        obtain ⟨p, prow, hfp, hact, htab⟩ := inv.committedSatisfied a row ha (.inr ⟨1, hp⟩) k hk
        obtain ⟨prow', hp', hact', htab'⟩ :=
          active_provider_preserved_two notActA hc other hfp hact htab
        exact ⟨p, prow', hp', hact', htab'⟩
      · by_cases eqc : b = c
        · subst b; rw [updc] at hb; cases hb
          rcases hcomm with h1 | ⟨_, h2⟩
          · simp [ChildRowSpec.toFiberRow] at h1
          · simp [ChildRowSpec.toFiberRow] at h2
        · have hpr := other b eqa eqc
          cases hb0 : fibers b with
          | none => simp [PreservesOtherRow, hb0, hb] at hpr
          | some r0 =>
            simp only [PreservesOtherRow, hb0, hb] at hpr
            have hcomm0 : r0.phase = .active ∨ ∃ r', r0.phase = .reloading r' := by
              simpa [hpr.1] using hcomm
            obtain ⟨p, prow, hfp, hact, htab⟩ :=
              inv.committedSatisfied b r0 hb0 hcomm0 k (hpr.2.2.1 ▸ hk)
            obtain ⟨prow', hp', hact', htab'⟩ :=
              active_provider_preserved_two notActA hc other hfp hact htab
            exact ⟨p, prow', hp', hact', htab'⟩

/-- Multi-step `quiesce-activate` run executing compiled stages. -/
inductive CutActivateSteps {Actor Key Val : Type} [DecidableEq Key] :
    (Actor → Option (FiberRow Key Val)) → (Actor → Option (FiberRow Key Val)) → Prop
  | refl (fibers) : CutActivateSteps fibers fibers
  | step {f₁ f₂ f₃ a} : CutActivateStep f₁ f₂ a → CutActivateSteps f₂ f₃ → CutActivateSteps f₁ f₃

theorem cutActivateSteps_preserves_inv {Actor Key Val : Type} [DecidableEq Key]
    {f₁ f₂ : Actor → Option (FiberRow Key Val)}
    (inv : ActivateInv f₁) (steps : CutActivateSteps f₁ f₂) : ActivateInv f₂ := by
  induction steps with
  | refl => exact inv
  | step st _ ih => exact ih (cutActivateStep_preserves_inv inv st)

/-- Constructive `QuietCut` derivation for ANY `CutActivateStep` normal form reachable
from an initial `ActivateInv` cut: executes the actual head stage of `row.pendingStages`
and instantiates the exact `ChildRowSpec` bound by `row.childTemplate` (zero fabricated
default children or tables!), deriving `noTransient`, `totalProvision`, `activeSatisfied`,
and `maximal` with zero post-hoc hypotheses on the final cut! -/
theorem quietCut_of_activate_run {Actor Key Val : Type} [DecidableEq Actor] [DecidableEq Key]
    [Nonempty Val]
    {f₀ fibers : Actor → Option (FiberRow Key Val)}
    (initInv : ActivateInv f₀)
    (steps : CutActivateSteps f₀ fibers)
    (hasFreshActor : ∃ c, fibers c = none)
    (activateNormal : ∀ a fibers', ¬ CutActivateStep fibers fibers' a) :
    QuietCut fibers := by
  have inv := cutActivateSteps_preserves_inv initInv steps
  obtain ⟨v0⟩ := ‹Nonempty Val›
  obtain ⟨freshC, hfreshC⟩ := hasFreshActor
  refine ⟨?_, inv.totalProvision, fun a row hfa hact => inv.committedSatisfied a row hfa (.inl hact), ?_⟩
  · intro a row hfa
    refine ⟨inv.noRetired a row hfa, ?_⟩
    cases hph : row.phase with
    | active => exact .inl rfl
    | inactive => exact .inr rfl
    | reloading rem =>
      obtain ⟨hgt, hlen, hsub, _⟩ := inv.reloadingStages a row rem hfa hph
      have hwfA := inv.compiledWF a row hfa
      have hneCA : freshC ≠ a := fun eq => by rw [eq, hfa] at hfreshC; cases hfreshC
      cases hpend : row.pendingStages with
      | nil => rw [hpend] at hlen; simp at hlen; omega
      | cons st rest =>
        have hstInComp : st ∈ row.compiledStages := hsub st (hpend ▸ List.mem_cons_self)
        cases hrest : rest with
        | nil =>
          subst hrest
          rw [hpend] at hlen
          have hrem1 : rem = 1 := by simpa using hlen.symm
          subst hrem1
          cases hinst : st.isInstantiate with
          | false =>
            let f' : Actor → Option (FiberRow Key Val) :=
              fun b => if b = a then some { row with
                phase := .active
                table := execStageTable row.table v0 st
                pendingStages := [] } else fibers b
            exact False.elim (activateNormal a f'
              (.finish v0 hfa hph hpend hinst (by simp [f'])
                (fun b hb => by simp [f', hb]; exact preservesOtherRow_refl _)))
          | true =>
            obtain ⟨cspec, hspec, _⟩ := hwfA.2.2 st hstInComp hinst
            let f' : Actor → Option (FiberRow Key Val) :=
              fun b => if b = a then some { row with
                phase := .active
                table := execStageTable row.table v0 st
                pendingStages := [] }
              else if b = freshC then some cspec.toFiberRow else fibers b
            exact False.elim (activateNormal a f'
              (.finishInstantiate v0 hneCA hfa hph hpend hinst hspec (by simp [f'])
                hfreshC (by simp [f', hneCA])
                (fun b hba hbc => by simp [f', hba, hbc]; exact preservesOtherRow_refl _)))
        | cons st2 rest2 =>
          subst hrest
          rw [hpend] at hlen
          have hrem : rem = rest2.length + 2 := by simpa using hlen.symm
          subst hrem
          cases hinst : st.isInstantiate with
          | false =>
            let f' : Actor → Option (FiberRow Key Val) :=
              fun b => if b = a then some { row with
                phase := .reloading (rest2.length + 1)
                table := execStageTable row.table v0 st
                pendingStages := st2 :: rest2 } else fibers b
            exact False.elim (activateNormal a f'
              (.iter (rem := rest2.length) v0 hfa hph hpend rfl hinst (by simp [f'])
                (fun b hb => by simp [f', hb]; exact preservesOtherRow_refl _)))
          | true =>
            obtain ⟨cspec, hspec, _⟩ := hwfA.2.2 st hstInComp hinst
            let f' : Actor → Option (FiberRow Key Val) :=
              fun b => if b = a then some { row with
                phase := .reloading (rest2.length + 1)
                table := execStageTable row.table v0 st
                pendingStages := st2 :: rest2 }
              else if b = freshC then some cspec.toFiberRow else fibers b
            exact False.elim (activateNormal a f'
              (.iterInstantiate (rem := rest2.length) v0 hneCA hfa hph hpend rfl hinst hspec (by simp [f'])
                hfreshC (by simp [f', hneCA])
                (fun b hba hbc => by simp [f', hba, hbc]; exact preservesOtherRow_refl _)))
    | unloading => exact False.elim (inv.noUnloading a row hfa hph)
  · intro a row hfa hinact
    have hnotReady : ¬ (∀ k ∈ row.requires, ∃ p prow, fibers p = some prow ∧ prow.phase = .active ∧ (prow.table k).isSome) := by
      intro hall
      have hne := (inv.compiledWF a row hfa).1
      cases hcs : row.compiledStages with
      | nil => exact hne hcs
      | cons st0 rest0 =>
        have hlen : row.compiledStages.length = rest0.length + 1 := by simp [hcs]
        let f' : Actor → Option (FiberRow Key Val) :=
          fun b => if b = a then some { row with
            phase := .reloading (rest0.length + 1)
            table := fun _ => none
            pendingStages := row.compiledStages } else fibers b
        have hready : ReadyToBegin fibers row := ⟨hinact, inv.noRetired a row hfa, hall⟩
        exact activateNormal a f'
          (.begin (rem := rest0.length) hfa hready hlen (by simp [f']) (fun b hb => by simp [f', hb]))
    have hex : ∃ k ∈ row.requires, ¬ ∃ p prow, fibers p = some prow ∧ prow.phase = .active ∧ (prow.table k).isSome := by
      by_cases h : ∃ k ∈ row.requires, ¬ ∃ p prow, fibers p = some prow ∧ prow.phase = .active ∧ (prow.table k).isSome
      · exact h
      · exact False.elim (hnotReady (fun k hk => Classical.byContradiction (fun hne => h ⟨k, hk, hne⟩)))
    obtain ⟨k, hk, hmiss⟩ := hex
    refine ⟨k, hk, fun p prow hfp hact => ?_⟩
    cases htab : prow.table k with
    | none => rfl
    | some v => exact False.elim (hmiss ⟨p, prow, hfp, hact, by simp [htab]⟩)

/-- Compiler-derived child-template lookup keyed directly by `:install` name or
declarative child index (`compile-plugin-fiber` in `cordis.registry`), eliminating any
caller-supplied `childTemplate` mapping. -/
def compiledChildTemplate {Key : Type} [DecidableEq Key] (lt : Key → Key → Bool)
    (p : PluginSpec Key) (pl : Placement Key) (installed : List Key) :
    StageOp Key → Option (ChildRowSpec Key)
  | .instantiateInstall k =>
    if k ∈ installed then
      some { requires := [], provides := [k], compiledStages := compileFiberStages [k] [] }
    else none
  | .instantiateDecl idx =>
    (p.children[idx]?).map fun c =>
      { requires := effectiveChildRequires p c pl
        provides := c.provides
        compiledStages := compileFiberStages (sortByKey lt c.provides)
          (sortByKey lt (effectiveChildExtends p c pl)) }
  | _ => none

/-- Construct the initial inactive parent `FiberRow` directly from the descriptor compiler
(`compilePluginStagesSorted` + `compiledChildTemplate`). -/
def compiledParentRow {Key Val : Type} [DecidableEq Key] (lt : Key → Key → Bool)
    (p : PluginSpec Key) (pl : Placement Key) (installed : List Key) : FiberRow Key Val :=
  { phase := .inactive
    retired := false
    requires := effectiveRequires p pl
    provides := p.provides
    table := fun _ => none
    compiledStages := (compilePluginStagesSorted lt p pl installed).1
    pendingStages := []
    childTemplate := compiledChildTemplate lt p pl installed }

/-- Constructive compiler-to-activation bridge: every parent `FiberRow` emitted by
`compiledParentRow` satisfies `CompiledStagesWF`, with every `.instantiateInstall k`
bound to `[.provide k]` and every `.instantiateDecl idx` bound to the exact compiled
stages of `p.children[idx]`. -/
theorem compiledParentRow_wf {Key Val : Type} [DecidableEq Key] (lt : Key → Key → Bool)
    (p : PluginSpec Key) (pl : Placement Key) (installed : List Key) :
    CompiledStagesWF (compiledParentRow (Val := Val) lt p pl installed) := by
  refine ⟨?_, ?_, ?_⟩
  · exact compileFiberStages_ne_nil _ _ _
  · intro k hk
    exact provide_mem_compileFiberStages ((mem_sortByKey lt p.provides k).mpr hk)
  · intro st hmem hinst
    rcases compilePluginStagesSorted_inst_bounds lt p pl installed hmem hinst with
      ⟨k, hk, rfl⟩ | ⟨idx, hlt, rfl⟩
    · refine ⟨{ requires := [], provides := [k], compiledStages := compileFiberStages [k] [] },
              by simp [compiledParentRow, compiledChildTemplate, hk], ?_⟩
      refine ⟨compileFiberStages_ne_nil [k] [] [], ?_, fun s hs => compileFiberStages_no_instantiate [k] [] hs⟩
      intro x hx
      exact provide_mem_compileFiberStages hx
    · have hget : p.children[idx]? = some (p.children[idx]'hlt) := List.getElem?_eq_getElem hlt
      let c := p.children[idx]'hlt
      refine ⟨{ requires := effectiveChildRequires p c pl
                provides := c.provides
                compiledStages := compileFiberStages (sortByKey lt c.provides)
                  (sortByKey lt (effectiveChildExtends p c pl)) },
              by simp [compiledParentRow, compiledChildTemplate, hget, c], ?_⟩
      refine ⟨compileFiberStages_ne_nil (sortByKey lt c.provides) (sortByKey lt (effectiveChildExtends p c pl)) [], ?_,
              fun s hs => compileFiberStages_no_instantiate (sortByKey lt c.provides)
                (sortByKey lt (effectiveChildExtends p c pl)) hs⟩
      intro x hx
      exact provide_mem_compileFiberStages ((mem_sortByKey lt c.provides x).mpr hx)

/-- O(1) `findActiveSlot` via `:active-providers` agrees EXACTLY with scanning the cut
for an active fiber binding `k` (both on presence and absence). -/
theorem findActiveSlot_exact {Actor Key Val : Type}
    {fibers : Actor → Option (FiberRow Key Val)}
    {idx : Key → Option Actor}
    (hIdx : ActiveProvidersIndex fibers idx) (k : Key) (a : Actor) (v : Val) :
    findActiveSlot fibers idx k = some (a, v) ↔
      ∃ row, fibers a = some row ∧ row.phase = .active ∧ row.table k = some v := by
  constructor
  · intro h
    unfold findActiveSlot at h
    cases hi : idx k with
    | none => simp [hi] at h
    | some a' =>
      obtain ⟨row, hfa, hact, _⟩ := (hIdx k a').mp hi
      simp only [hi, hfa] at h
      cases htab : row.table k with
      | none => simp [htab] at h
      | some v' =>
        simp only [htab, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨row, hfa, hact, htab⟩
  · rintro ⟨row, hfa, hact, htab⟩
    have hi : idx k = some a := (hIdx k a).mpr ⟨row, hfa, hact, by simp [htab]⟩
    simp [findActiveSlot, hi, hfa, htab]

/-- Absence exactness: `findActiveSlot` returns `none` iff NO active fiber in the cut binds `k`. -/
theorem findActiveSlot_none_iff {Actor Key Val : Type}
    {fibers : Actor → Option (FiberRow Key Val)}
    {idx : Key → Option Actor}
    (hIdx : ActiveProvidersIndex fibers idx) (k : Key) :
    findActiveSlot fibers idx k = none ↔
      ∀ a row, fibers a = some row → row.phase = .active → row.table k = none := by
  constructor
  · intro hnone a row hfa hact
    cases htab : row.table k with
    | none => rfl
    | some v =>
      have hsome := (findActiveSlot_exact hIdx k a v).mpr ⟨row, hfa, hact, htab⟩
      rw [hnone] at hsome
      cases hsome
  · intro hall
    cases hf : findActiveSlot fibers idx k with
    | none => rfl
    | some av =>
      obtain ⟨row, hfa, hact, htab⟩ := (findActiveSlot_exact hIdx k av.1 av.2).mp hf
      rw [hall av.1 row hfa hact] at htab
      cases htab

/-! ### 4. Ranked-Attachment Schedule Confluence -/

/-- Apply a list of layers in any execution schedule order via `Slot.addLayer`. -/
def applySchedule {Id Val : Type} [DecidableEq Id]
    (s : Slot Id Val) (ls : List (Layer Id Val)) : Slot Id Val :=
  ls.foldl addLayer s

private theorem applySchedule_wf {Id Val : Type} [DecidableEq Id]
    {s : Slot Id Val} {ls : List (Layer Id Val)}
    (wf : SlotWF s) (hmod : s.options.unmodifiable = false)
    (hIds : DistinctIds (s.layers ++ ls))
    (hRanks : DistinctRanks (s.layers ++ ls)) :
    SlotWF (applySchedule s ls) ∧ (applySchedule s ls).layers = s.layers ++ ls := by
  induction ls generalizing s with
  | nil =>
    simp [applySchedule, wf]
  | cons l rest ih =>
    simp only [applySchedule, List.foldl_cons]
    have freshId : ∀ x ∈ s.layers, x.id ≠ l.id := by
      unfold DistinctIds at hIds
      have hpw := List.pairwise_append.mp hIds
      intro x hx; exact hpw.2.2 x hx l (.head rest)
    have freshRank : ∀ x ∈ s.layers, x.rank ≠ l.rank := by
      unfold DistinctRanks at hRanks
      have hpw := List.pairwise_append.mp hRanks
      intro x hx; exact hpw.2.2 x hx l (.head rest)
    have wf1 := addLayer_wf wf hmod freshId freshRank
    have hlayers1 : (addLayer s l).layers = s.layers ++ [l] := by
      rw [addLayer_layers]
      have put_eq : ∀ (ls : List (Layer Id Val)), (∀ x ∈ ls, x.id ≠ l.id) → putLayer ls l = ls ++ [l] := by
        intro ls
        induction ls with
        | nil => intro _; rfl
        | cons x xs ih2 =>
          intro hf
          unfold putLayer
          have hne : (x.id == l.id) = false := beq_false_of_ne (hf x (.head xs))
          simp only [hne, Bool.false_eq_true, ↓reduceIte, List.cons_append]
          rw [ih2 (fun y hy => hf y (.tail x hy))]
      exact put_eq s.layers freshId
    have hIds1 : DistinctIds ((addLayer s l).layers ++ rest) := by
      rw [hlayers1, List.append_assoc]; exact hIds
    have hRanks1 : DistinctRanks ((addLayer s l).layers ++ rest) := by
      rw [hlayers1, List.append_assoc]; exact hRanks
    obtain ⟨wfEnd, hEnd⟩ := ih wf1 (by simp [hmod]) hIds1 hRanks1
    refine ⟨wfEnd, ?_⟩
    change (applySchedule (addLayer s l) rest).layers = _
    rw [hEnd, hlayers1, List.append_assoc]
    rfl

/-- Ranked-attachment schedule confluence: any two activation schedules landing the same
set of fresh ranked layers (in ANY permutation order) onto a modifiable well-formed slot
produce the **exact same `slotResult`** (even when user transforms do not commute). -/
theorem schedule_confluence_ranked {Id Val : Type} [DecidableEq Id]
    {s : Slot Id Val} {ls₁ ls₂ : List (Layer Id Val)}
    (wf : SlotWF s) (hmod : s.options.unmodifiable = false)
    (hIds₁ : DistinctIds (s.layers ++ ls₁)) (hRanks₁ : DistinctRanks (s.layers ++ ls₁))
    (hIds₂ : DistinctIds (s.layers ++ ls₂)) (hRanks₂ : DistinctRanks (s.layers ++ ls₂))
    (sameSet : ∀ l, l ∈ ls₁ ↔ l ∈ ls₂) :
    slotResult (applySchedule s ls₁) = slotResult (applySchedule s ls₂) := by
  obtain ⟨wf₁, hl₁⟩ := applySchedule_wf wf hmod hIds₁ hRanks₁
  obtain ⟨wf₂, hl₂⟩ := applySchedule_wf wf hmod hIds₂ hRanks₂
  have hbase : ∀ (t : Slot Id Val) (xs : List (Layer Id Val)),
      (applySchedule t xs).base = t.base ∧ (applySchedule t xs).options = t.options := by
    intro t xs
    induction xs generalizing t with
    | nil => exact ⟨rfl, rfl⟩
    | cons x rest ih =>
      simp only [applySchedule, List.foldl_cons]
      have ⟨hb, ho⟩ := ih (addLayer t x)
      simp only [addLayer_base, addLayer_options] at hb ho
      exact ⟨hb, ho⟩
  rw [slotResult_eq_recompute wf₁, slotResult_eq_recompute wf₂]
  rw [(hbase s ls₁).1, (hbase s ls₁).2, (hbase s ls₂).1, (hbase s ls₂).2]
  have hsort : sortLayers (applySchedule s ls₁).layers = sortLayers (applySchedule s ls₂).layers := by
    apply sortLayers_eq_of_mem_iff wf₁.nodupRanks wf₂.nodupRanks
    intro z
    rw [hl₁, hl₂, List.mem_append, List.mem_append, sameSet z]
  have hemp : (applySchedule s ls₁).layers.isEmpty = (applySchedule s ls₂).layers.isEmpty := by
    cases h1 : (applySchedule s ls₁).layers with
    | nil =>
      have h2 : (applySchedule s ls₂).layers = [] := by
        cases h2' : (applySchedule s ls₂).layers with
        | nil => rfl
        | cons y ys =>
          have hy : y ∈ (applySchedule s ls₂).layers := by rw [h2']; exact .head _
          rw [hl₂] at hy
          have hy1 : y ∈ (applySchedule s ls₁).layers := by
            rw [hl₁]; rcases List.mem_append.mp hy with ha | hb
            · exact List.mem_append_left _ ha
            · exact List.mem_append_right _ ((sameSet y).mpr hb)
          rw [h1] at hy1; cases hy1
      rw [h2]
    | cons x xs =>
      cases h2 : (applySchedule s ls₂).layers with
      | nil =>
        have hx : x ∈ (applySchedule s ls₁).layers := by rw [h1]; exact .head _
        rw [hl₁] at hx
        have hx2 : x ∈ (applySchedule s ls₂).layers := by
          rw [hl₂]; rcases List.mem_append.mp hx with ha | hb
          · exact List.mem_append_left _ ha
          · exact List.mem_append_right _ ((sameSet x).mp hb)
        rw [h2] at hx2; cases hx2
      | cons _ _ => rfl
  unfold recomputeSlot
  rw [hemp, hsort]

end CordisHost.Quiescence
