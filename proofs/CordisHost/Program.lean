import Cordis.Stages
import Cordis.Calculus

/-!
Dynamic stage-program growth and reachability-based stage reclamation (`gc-stages`).

The Cordis host (`cordis.registry`) allocates fresh, never-reused stage labels into a
finite partial map `:program` and periodically prunes labels unreachable from resident
fibers' component entries and active reloading PCs. This module proves that along any
single execution branch (committed or speculative), monotonic extension and
reachability-based pruning agree with a single fixed total union program at every
reachable instruction, and that every legal kernel step preserves closedness of the
live program.
-/
namespace CordisHost.Program

open Cordis Cordis.Calculus Cordis.Stages

universe u

section Generic

variable {Name Key Value Code Error : Type u}

/-- A finite/partial host stage map: missing labels disable kernel landings. -/
abbrev LiveProgram (Name Key Value Code Error : Type u) :=
  Code → Option (Instruction Name Key Value Code Error)

/-- A fixed total kernel program (as quantified over by `Cordis` and `CordisClojure`). -/
abbrev TotalProgram (Name Key Value Code Error : Type u) :=
  Code → Instruction Name Key Value Code Error

/-- One-step control-flow edge in a live program: either a continuation label from
`next` or the entry label of an instantiated child component. -/
def StepEdge (lp : LiveProgram Name Key Value Code Error) (c c' : Code) : Prop :=
  ∃ instr, lp c = some instr ∧
    ((∃ o, instr.next o = some c') ∨
     (∃ comp, instr.action = .instantiate comp ∧ comp.entry = c'))

/-- Reachability closure from an arbitrary seed predicate in a live program. -/
inductive Reachable (lp : LiveProgram Name Key Value Code Error) (seed : Code → Prop) : Code → Prop
  | base {c} : seed c → Reachable lp seed c
  | edge {c c'} : Reachable lp seed c → StepEdge lp c c' → Reachable lp seed c'

/-- Seed labels of a Cordis registry cut: every resident fiber's component entry and
every reloading fiber's current PC. -/
def Seed (r : Registry Name Key Value Code (Inverse Name Key Value) Error) (c : Code) : Prop :=
  ∃ a f, r a = some f ∧
    (f.component.entry = c ∨ ∃ pc acc view, f.phase = .reloading pc acc view ∧ pc = c)

/-- Every label in `S` is defined in `lp`. -/
def DefinedOn (lp : LiveProgram Name Key Value Code Error) (S : Code → Prop) : Prop :=
  ∀ c, S c → (lp c).isSome

/-- Every label reachable from `seed` in `lp` is defined in `lp`. -/
def ClosedFrom (lp : LiveProgram Name Key Value Code Error) (seed : Code → Prop) : Prop :=
  DefinedOn lp (Reachable lp seed)

/-- Every defined label in `lp` agrees with the fixed total union program `union`. -/
def AgreesWith (lp : LiveProgram Name Key Value Code Error)
    (union : TotalProgram Name Key Value Code Error) : Prop :=
  ∀ c instr, lp c = some instr → union c = instr

/-- Monotonic program extension: every previously defined label retains its instruction. -/
def Extends (lp lp' : LiveProgram Name Key Value Code Error) : Prop :=
  ∀ c instr, lp c = some instr → lp' c = some instr

/-- Prune a live program to labels satisfying `keep` (modeling `gc-stages`). -/
def prune (lp : LiveProgram Name Key Value Code Error) (keep : Code → Prop)
    [DecidablePred keep] : LiveProgram Name Key Value Code Error :=
  fun c => if keep c then lp c else none

theorem reachable_mono {lp : LiveProgram Name Key Value Code Error} {s₁ s₂ : Code → Prop}
    (sub : ∀ c, s₁ c → s₂ c) {c : Code} (h : Reachable lp s₁ c) : Reachable lp s₂ c := by
  induction h with
  | base hs => exact .base (sub _ hs)
  | edge _ e ih => exact .edge ih e

theorem reachable_of_extends {lp lp' : LiveProgram Name Key Value Code Error}
    (ext : Extends lp lp') {seed : Code → Prop} {c : Code} (h : Reachable lp seed c) :
    Reachable lp' seed c := by
  induction h with
  | base hs => exact .base hs
  | edge _ e ih =>
    obtain ⟨instr, atC, succ⟩ := e
    exact .edge ih ⟨instr, ext _ _ atC, succ⟩

theorem extends_closedFrom {lp lp' : LiveProgram Name Key Value Code Error}
    (ext : Extends lp lp') {seed : Code → Prop} (closed : ClosedFrom lp seed) :
    ∀ c, Reachable lp' seed c ↔ Reachable lp seed c := by
  intro c
  constructor
  · intro h
    induction h with
    | base hs => exact .base hs
    | edge h' e ih =>
      obtain ⟨instr', atC', succ⟩ := e
      have defC : (lp _).isSome := closed _ ih
      obtain ⟨instr, atC⟩ := Option.isSome_iff_exists.mp defC
      have same : instr' = instr := Option.some.inj (atC'.symm.trans (ext _ _ atC))
      rw [same] at succ
      exact .edge ih ⟨instr, atC, succ⟩
  · exact reachable_of_extends ext

theorem closedFrom_of_extends {lp lp' : LiveProgram Name Key Value Code Error}
    (ext : Extends lp lp') {seed : Code → Prop} (closed : ClosedFrom lp seed) :
    ClosedFrom lp' seed := by
  intro c hc
  have inOld := (extends_closedFrom ext closed c).mp hc
  obtain ⟨instr, atC⟩ := Option.isSome_iff_exists.mp (closed c inOld)
  simp [ext c instr atC]

theorem closedFrom_union {lp : LiveProgram Name Key Value Code Error} {s₁ s₂ : Code → Prop}
    (c₁ : ClosedFrom lp s₁) (c₂ : ClosedFrom lp s₂) :
    ClosedFrom lp (fun c => s₁ c ∨ s₂ c) := by
  intro c hc
  have split : ∀ x, Reachable lp (fun y => s₁ y ∨ s₂ y) x → Reachable lp s₁ x ∨ Reachable lp s₂ x := by
    intro x hx
    induction hx with
    | base h => rcases h with h1 | h2
                · exact .inl (.base h1)
                · exact .inr (.base h2)
    | edge _ e ih => rcases ih with h1 | h2
                     · exact .inl (.edge h1 e)
                     · exact .inr (.edge h2 e)
  rcases split c hc with h1 | h2
  · exact c₁ c h1
  · exact c₂ c h2

theorem prune_agreesWith {lp : LiveProgram Name Key Value Code Error}
    {union : TotalProgram Name Key Value Code Error} {keep : Code → Prop} [DecidablePred keep]
    (ag : AgreesWith lp union) : AgreesWith (prune lp keep) union := by
  intro c instr h
  unfold prune at h
  split at h
  · exact ag c instr h
  · cases h

theorem prune_eq_on_keep {lp : LiveProgram Name Key Value Code Error}
    {keep : Code → Prop} [DecidablePred keep] {c : Code} (hk : keep c) :
    prune lp keep c = lp c := by
  simp [prune, hk]

theorem prune_preserves_reachable {lp : LiveProgram Name Key Value Code Error}
    {seed keep : Code → Prop} [DecidablePred keep]
    (covers : ∀ c, Reachable lp seed c → keep c) (c : Code) :
    Reachable (prune lp keep) seed c ↔ Reachable lp seed c := by
  constructor
  · intro h
    induction h with
    | base hs => exact .base hs
    | edge _ e ih =>
      obtain ⟨instr, atC, succ⟩ := e
      rw [prune_eq_on_keep (covers _ ih)] at atC
      exact .edge ih ⟨instr, atC, succ⟩
  · intro h
    induction h with
    | base hs => exact .base hs
    | edge hprev e ih =>
      obtain ⟨instr, atC, succ⟩ := e
      have hk := covers _ hprev
      exact .edge ih ⟨instr, by rwa [prune_eq_on_keep hk], succ⟩

theorem prune_preserves_closedFrom {lp : LiveProgram Name Key Value Code Error}
    {seed keep : Code → Prop} [DecidablePred keep]
    (covers : ∀ c, Reachable lp seed c → keep c)
    (closed : ClosedFrom lp seed) :
    ClosedFrom (prune lp keep) seed := by
  intro c hc
  have inOld := (prune_preserves_reachable covers c).mp hc
  rw [prune_eq_on_keep (covers c inOld)]
  exact closed c inOld

theorem lookup_eq_union {lp : LiveProgram Name Key Value Code Error}
    {union : TotalProgram Name Key Value Code Error} {seed : Code → Prop}
    (ag : AgreesWith lp union) (closed : ClosedFrom lp seed)
    {c : Code} (hr : Reachable lp seed c) :
    lp c = some (union c) := by
  obtain ⟨instr, atC⟩ := Option.isSome_iff_exists.mp (closed c hr)
  rw [atC, ag c instr atC]

theorem closedFrom_subset {lp : LiveProgram Name Key Value Code Error} {s₁ s₂ : Code → Prop}
    (sub : ∀ c, s₁ c → Reachable lp s₂ c) (closed : ClosedFrom lp s₂) :
    ClosedFrom lp s₁ := by
  intro c hc
  have inS₂ : Reachable lp s₂ c := by
    induction hc with
    | base hs => exact sub _ hs
    | edge _ e ih => exact .edge ih e
  exact closed c inS₂

end Generic

section DecidableGC

variable {Code : Type}

/-- Executable finite stage specification matching `cordis.registry`'s `:program` entries
(constant optional `:next` label plus optional `:instantiate` child entry label). -/
structure StageNode (Code : Type) where
  next : Option Code := none
  childEntry : Option Code := none
  deriving DecidableEq, Repr

/-- Executable breadth-first/worklist reachability over a finite list of `(label, StageNode)`
entries, mirroring `cordis.registry/reachable-labels` with a fuel bound. -/
def reachableStep [DecidableEq Code] (prog : List (Code × StageNode Code))
    (seen : List Code) : List Code :=
  let nexts := seen.flatMap fun c =>
    match prog.find? (fun p => p.1 == c) with
    | none => []
    | some (_, node) =>
      (match node.next with | some n => [n] | none => []) ++
      (match node.childEntry with | some e => [e] | none => [])
  nexts.foldl (fun acc x => if x ∈ acc then acc else x :: acc) seen

def reachableIter [DecidableEq Code] (prog : List (Code × StageNode Code)) :
    Nat → List Code → List Code
  | 0, seen => seen
  | fuel + 1, seen =>
    let seen' := reachableStep prog seen
    if seen'.length == seen.length then seen else reachableIter prog fuel seen'

/-- Executable `reachable-labels` matching `cordis.registry/reachable-labels`.
Fuel `2 * prog.length + 1` exceeds the maximum number of distinct target labels
(`next` and `childEntry`) in `prog`, guaranteeing convergence to the exact least
fixpoint of `FiniteEdge`. -/
def reachableLabels [DecidableEq Code] (prog : List (Code × StageNode Code))
    (seeds : List Code) : List Code :=
  let init := seeds.foldl (fun acc x => if x ∈ acc then acc else x :: acc) []
  reachableIter prog (2 * prog.length + 1) init

/-- Executable `gc-stages` filtering a finite program map to reachable labels. -/
def gcStages [DecidableEq Code] (prog : List (Code × StageNode Code))
    (seeds : List Code) : List (Code × StageNode Code) :=
  let keep := reachableLabels prog seeds
  prog.filter (fun p => p.1 ∈ keep)

/-- Executable auxiliary stage-table GC (models pruning `:draws` and `:op-specs` to
`reachable-labels` in `cordis.registry/gc-stages`). -/
def gcAuxMap [DecidableEq Code] {Aux : Type} (prog : List (Code × StageNode Code))
    (seeds : List Code) (aux : List (Code × Aux)) : List (Code × Aux) :=
  let keep := reachableLabels prog seeds
  aux.filter (fun p => p.1 ∈ keep)

/-- One-step edge in a finite `StageNode` map (matching `StepEdge` for constant continuations
and `:instantiate` child entries). -/
def FiniteEdge [DecidableEq Code] (prog : List (Code × StageNode Code)) (c c' : Code) : Prop :=
  ∃ node, prog.find? (fun p => p.1 == c) = some (c, node) ∧
    (node.next = some c' ∨ node.childEntry = some c')

/-- Inductive semantic reachability over a finite `StageNode` map. -/
inductive FiniteReachable [DecidableEq Code] (prog : List (Code × StageNode Code))
    (seeds : List Code) : Code → Prop
  | base {c} : c ∈ seeds → FiniteReachable prog seeds c
  | edge {c c'} : FiniteReachable prog seeds c → FiniteEdge prog c c' → FiniteReachable prog seeds c'

/-- All target labels (`next` and `childEntry`) mentioned anywhere in `prog`. -/
private def allTargets (prog : List (Code × StageNode Code)) : List Code :=
  prog.flatMap (fun p =>
    (match p.2.next with | some n => [n] | none => []) ++
    (match p.2.childEntry with | some e => [e] | none => []))

private theorem allTargets_length_le (prog : List (Code × StageNode Code)) :
    (allTargets prog).length ≤ 2 * prog.length := by
  induction prog with
  | nil => simp [allTargets]
  | cons p ps ih =>
    unfold allTargets at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 : (match p.2.next with | some n => [n] | none => []).length ≤ 1 := by
      cases p.2.next <;> simp
    have h2 : (match p.2.childEntry with | some e => [e] | none => []).length ≤ 1 := by
      cases p.2.childEntry <;> simp
    omega

private theorem dedup_foldl_nodup [DecidableEq Code] (xs acc : List Code)
    (hacc : acc.Nodup) :
    (xs.foldl (fun a y => if y ∈ a then a else y :: a) acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons y ys ih =>
    simp only [List.foldl_cons]
    by_cases hy : y ∈ acc
    · simp only [if_pos hy]; exact ih acc hacc
    · simp only [if_neg hy]; exact ih (y :: acc) (List.nodup_cons.mpr ⟨hy, hacc⟩)

private theorem dedup_foldl_length_ge [DecidableEq Code] (xs acc : List Code) :
    acc.length ≤ (xs.foldl (fun a y => if y ∈ a then a else y :: a) acc).length := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    simp only [List.foldl_cons]
    by_cases hy : y ∈ acc
    · simp only [if_pos hy]; exact ih acc
    · simp only [if_neg hy]
      have h := ih (y :: acc)
      simp only [List.length_cons] at h
      omega

private theorem dedup_foldl_length_gt_of_fresh [DecidableEq Code] (xs acc : List Code)
    {x : Code} (hx : x ∈ xs) (hfresh : x ∉ acc) :
    acc.length < (xs.foldl (fun a y => if y ∈ a then a else y :: a) acc).length := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp only [if_neg hfresh]
      have h := dedup_foldl_length_ge ys (x :: acc)
      simp only [List.length_cons] at h
      omega
    · by_cases hy : y ∈ acc
      · simp only [if_pos hy]; exact ih acc hmem hfresh
      · simp only [if_neg hy]
        have h := dedup_foldl_length_ge ys (y :: acc)
        simp only [List.length_cons] at h
        omega

private theorem nodup_length_le_of_subset [DecidableEq Code] {xs ys : List Code}
    (hn : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    have hx : x ∈ ys := sub x (.head xs)
    have hsub' : ∀ z ∈ xs, z ∈ ys.erase x := by
      intro z hz
      have hne : z ≠ x := fun eq => hn.1 (eq ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (sub z (.tail x hz))
    have hle := ih hn.2 hsub'
    have herase : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hx]
      have hpos : 0 < ys.length := List.length_pos_of_mem hx
      omega
    simp only [List.length_cons]
    omega

private theorem mem_dedup_foldl [DecidableEq Code] (xs acc : List Code) (x : Code) :
    x ∈ xs.foldl (fun a y => if y ∈ a then a else y :: a) acc ↔ x ∈ acc ∨ x ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases hy : y ∈ acc
    · simp only [if_pos hy]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl h
        · exact .inl hy
        · exact .inr h
    · simp only [if_neg hy, List.mem_cons]
      constructor
      · rintro ((rfl | h) | h)
        · exact .inr (.inl rfl)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl (.inr h)
        · exact .inl (.inl rfl)
        · exact .inr h

theorem mem_reachableStep_of_mem [DecidableEq Code] (prog : List (Code × StageNode Code))
    (seen : List Code) {x : Code} (hx : x ∈ seen) : x ∈ reachableStep prog seen := by
  unfold reachableStep
  exact (mem_dedup_foldl _ _ _).mpr (.inl hx)

theorem mem_reachableStep_of_edge [DecidableEq Code] (prog : List (Code × StageNode Code))
    (seen : List Code) {c c' : Code} (hc : c ∈ seen) (he : FiniteEdge prog c c') :
    c' ∈ reachableStep prog seen := by
  obtain ⟨node, hfind, hsucc⟩ := he
  unfold reachableStep
  apply (mem_dedup_foldl _ _ _).mpr
  right
  apply List.mem_flatMap.mpr
  refine ⟨c, hc, ?_⟩
  rw [hfind]
  dsimp only
  rcases hsucc with hn | he'
  · rw [hn]; simp
  · rw [he']; simp

private theorem reachableStep_nodup [DecidableEq Code] (prog : List (Code × StageNode Code))
    (seen : List Code) (hn : seen.Nodup) : (reachableStep prog seen).Nodup :=
  dedup_foldl_nodup _ _ hn

private theorem reachableStep_subset_union [DecidableEq Code] (prog : List (Code × StageNode Code))
    (seen base : List Code) (hsub : ∀ x ∈ seen, x ∈ base ++ allTargets prog) :
    ∀ x ∈ reachableStep prog seen, x ∈ base ++ allTargets prog := by
  intro x hx
  unfold reachableStep at hx
  rcases (mem_dedup_foldl _ _ _).mp hx with h1 | h2
  · exact hsub x h1
  · apply List.mem_append_right
    obtain ⟨c, _, hstep⟩ := List.mem_flatMap.mp h2
    cases hf : prog.find? (fun p => p.1 == c) with
    | none => rw [hf] at hstep; cases hstep
    | some p =>
      rw [hf] at hstep
      have hmem : p ∈ prog := List.mem_of_find?_eq_some hf
      exact List.mem_flatMap.mpr ⟨p, hmem, hstep⟩

private theorem reachableStep_sound_mem [DecidableEq Code] (prog : List (Code × StageNode Code))
    (seeds seen : List Code)
    (hsound : ∀ x ∈ seen, FiniteReachable prog seeds x) :
    ∀ x ∈ reachableStep prog seen, FiniteReachable prog seeds x := by
  intro x hx
  unfold reachableStep at hx
  rcases (mem_dedup_foldl _ _ _).mp hx with h1 | h2
  · exact hsound x h1
  · obtain ⟨c, hc, hstep⟩ := List.mem_flatMap.mp h2
    cases hf : prog.find? (fun p => p.1 == c) with
    | none => rw [hf] at hstep; cases hstep
    | some p =>
      rw [hf] at hstep
      rcases p with ⟨k, node⟩
      have hk : k = c := beq_iff_eq.mp (List.find?_some (p := fun q : Code × StageNode Code => q.1 == c) hf)
      subst hk
      apply FiniteReachable.edge (hsound k hc)
      refine ⟨node, hf, ?_⟩
      rcases List.mem_append.mp hstep with hn | he'
      · cases hnn : node.next with
        | none => rw [hnn] at hn; cases hn
        | some n =>
          rw [hnn] at hn
          rcases List.mem_singleton.mp hn with rfl
          exact .inl rfl
      · cases hee : node.childEntry with
        | none => rw [hee] at he'; cases he'
        | some e =>
          rw [hee] at he'
          rcases List.mem_singleton.mp he' with rfl
          exact .inr rfl

private theorem reachableStep_closed_of_eq_len [DecidableEq Code]
    (prog : List (Code × StageNode Code)) (seen : List Code)
    (heq : (reachableStep prog seen).length = seen.length) :
    ∀ c c', c ∈ seen → FiniteEdge prog c c' → c' ∈ seen := by
  intro c c' hc hedge
  by_cases hmem : c' ∈ seen
  · exact hmem
  · obtain ⟨node, hfind, hsucc⟩ := hedge
    have hmemNext : c' ∈ seen.flatMap (fun x =>
        match prog.find? (fun p => p.1 == x) with
        | none => []
        | some (_, nd) =>
          (match nd.next with | some n => [n] | none => []) ++
          (match nd.childEntry with | some e => [e] | none => [])) := by
      apply List.mem_flatMap.mpr
      refine ⟨c, hc, ?_⟩
      rw [hfind]
      dsimp only
      rcases hsucc with hn | he'
      · rw [hn]; simp
      · rw [he']; simp
    have hgt : seen.length < (reachableStep prog seen).length :=
      dedup_foldl_length_gt_of_fresh _ seen hmemNext hmem
    omega

private theorem reachableIter_closed [DecidableEq Code] (prog : List (Code × StageNode Code))
    (base : List Code) (fuel : Nat) (seen : List Code)
    (hn : seen.Nodup)
    (hsub : ∀ x ∈ seen, x ∈ base ++ allTargets prog)
    (hfuel : base.length + (allTargets prog).length < seen.length + fuel) :
    ∀ c c', c ∈ reachableIter prog fuel seen → FiniteEdge prog c c' →
      c' ∈ reachableIter prog fuel seen := by
  induction fuel generalizing seen with
  | zero =>
    have hle : seen.length ≤ (base ++ allTargets prog).length := nodup_length_le_of_subset hn hsub
    rw [List.length_append] at hle
    omega
  | succ n ih =>
    unfold reachableIter
    dsimp only
    by_cases heq : ((reachableStep prog seen).length == seen.length) = true
    · simp only [if_pos heq]
      exact reachableStep_closed_of_eq_len prog seen (beq_iff_eq.mp heq)
    · simp only [if_neg heq]
      have hge : seen.length ≤ (reachableStep prog seen).length := by
        unfold reachableStep; dsimp only; exact dedup_foldl_length_ge _ seen
      have hne : (reachableStep prog seen).length ≠ seen.length := fun e => heq (beq_iff_eq.mpr e)
      have hlt : seen.length < (reachableStep prog seen).length := by omega
      exact ih (reachableStep prog seen) (reachableStep_nodup prog seen hn)
        (reachableStep_subset_union prog seen base hsub) (by omega)

theorem mem_reachableIter_of_mem [DecidableEq Code] (prog : List (Code × StageNode Code))
    (fuel : Nat) (seen : List Code) {x : Code} (hx : x ∈ seen) :
    x ∈ reachableIter prog fuel seen := by
  induction fuel generalizing seen with
  | zero => exact hx
  | succ n ih =>
    unfold reachableIter
    dsimp only
    split
    · exact hx
    · exact ih _ (mem_reachableStep_of_mem prog seen hx)

theorem seed_mem_reachableLabels [DecidableEq Code] (prog : List (Code × StageNode Code))
    (seeds : List Code) {c : Code} (hc : c ∈ seeds) : c ∈ reachableLabels prog seeds := by
  unfold reachableLabels
  apply mem_reachableIter_of_mem
  exact (mem_dedup_foldl seeds [] c).mpr (.inr hc)

/-- Full completeness of executable `reachableLabels`: EVERY label semantically reachable
from `seeds` along `next` and `childEntry` edges in `prog` is retained. -/
theorem reachableLabels_complete [DecidableEq Code] (prog : List (Code × StageNode Code))
    (seeds : List Code) {c : Code} (hr : FiniteReachable prog seeds c) :
    c ∈ reachableLabels prog seeds := by
  have hclosed : ∀ x y, x ∈ reachableLabels prog seeds → FiniteEdge prog x y →
      y ∈ reachableLabels prog seeds := by
    unfold reachableLabels
    dsimp only
    let init := seeds.foldl (fun acc x => if x ∈ acc then acc else x :: acc) []
    have hnodup : init.Nodup := dedup_foldl_nodup seeds [] List.nodup_nil
    have hsub : ∀ x ∈ init, x ∈ init ++ allTargets prog := fun x hx => List.mem_append_left _ hx
    have hbound := allTargets_length_le prog
    exact reachableIter_closed prog init (2 * prog.length + 1) init hnodup hsub (by omega)
  induction hr with
  | base hs => exact seed_mem_reachableLabels prog seeds hs
  | edge _ hedge ih => exact hclosed _ _ ih hedge

/-- Soundness of executable `reachableLabels`: every returned label is semantically
reachable from `seeds` in `prog`. -/
theorem reachableLabels_sound [DecidableEq Code] (prog : List (Code × StageNode Code))
    (seeds : List Code) {c : Code} (hc : c ∈ reachableLabels prog seeds) :
    FiniteReachable prog seeds c := by
  have iter_sound : ∀ fuel seen, (∀ x ∈ seen, FiniteReachable prog seeds x) →
      ∀ x ∈ reachableIter prog fuel seen, FiniteReachable prog seeds x := by
    intro fuel
    induction fuel with
    | zero => intro seen hs x hx; exact hs x hx
    | succ n ih =>
      intro seen hs x hx
      unfold reachableIter at hx
      dsimp only at hx
      split at hx
      · exact hs x hx
      · exact ih _ (reachableStep_sound_mem prog seeds seen hs) x hx
  unfold reachableLabels at hc
  apply iter_sound (2 * prog.length + 1) _ _ c hc
  intro x hx
  rcases (mem_dedup_foldl seeds [] x).mp hx with h | h
  · cases h
  · exact .base h

/-- Exact characterization of executable `reachableLabels`. -/
theorem mem_reachableLabels_iff [DecidableEq Code] (prog : List (Code × StageNode Code))
    (seeds : List Code) (c : Code) :
    c ∈ reachableLabels prog seeds ↔ FiniteReachable prog seeds c :=
  ⟨reachableLabels_sound prog seeds, reachableLabels_complete prog seeds⟩

/-- Executable `gcStages` retains every program entry whose label is semantically reachable. -/
theorem gcStages_retains_reachable [DecidableEq Code] (prog : List (Code × StageNode Code))
    (seeds : List Code) {entry : Code × StageNode Code}
    (hmem : entry ∈ prog) (hreach : FiniteReachable prog seeds entry.1) :
    entry ∈ gcStages prog seeds := by
  unfold gcStages
  exact List.mem_filter.mpr ⟨hmem, decide_eq_true (reachableLabels_complete prog seeds hreach)⟩

/-- Executable auxiliary map GC (`:draws`, `:op-specs`) retains every entry whose stage
label is semantically reachable. -/
theorem gcAuxMap_retains_reachable [DecidableEq Code] {Aux : Type}
    (prog : List (Code × StageNode Code)) (seeds : List Code)
    (aux : List (Code × Aux)) {entry : Code × Aux}
    (hmem : entry ∈ aux) (hreach : FiniteReachable prog seeds entry.1) :
    entry ∈ gcAuxMap prog seeds aux := by
  unfold gcAuxMap
  exact List.mem_filter.mpr ⟨hmem, decide_eq_true (reachableLabels_complete prog seeds hreach)⟩

end DecidableGC

section HostStageBridge

variable {Name Key Value Code Error : Type}

/-- A compiled host stage (`{:action ..., :next ...}` in `cordis.registry`): an action
together with a static optional continuation label. -/
structure HostStage (Name Key Value Code Error : Type) where
  action : Action Name Key Value Code Error
  next : Option Code

/-- Convert a `HostStage` to a kernel `Instruction` with a constant continuation. -/
def HostStage.toInstruction (hs : HostStage Name Key Value Code Error) :
    Instruction Name Key Value Code Error :=
  { action := hs.action, next := fun _ => hs.next }

/-- Project a `HostStage` to its finite reachability `StageNode`. -/
def HostStage.toNode (hs : HostStage Name Key Value Code Error) : StageNode Code :=
  { next := hs.next
    childEntry :=
      match hs.action with
      | .instantiate comp => some comp.entry
      | _ => none }

/-- Interpret a finite host stage map as a `LiveProgram` via key lookup. -/
def evalHostProgram [DecidableEq Code] (entries : List (Code × HostStage Name Key Value Code Error)) :
    LiveProgram Name Key Value Code Error :=
  fun c => (entries.find? (fun p => p.1 == c)).map (fun p => p.2.toInstruction)

/-- Project a finite host stage map to its `StageNode` graph for `reachableLabels`. -/
def toStageNodes (entries : List (Code × HostStage Name Key Value Code Error)) :
    List (Code × StageNode Code) :=
  entries.map (fun p => (p.1, p.2.toNode))

/-- Executable host `gc-stages` directly over compiled `HostStage` entries. -/
def gcHostStages [DecidableEq Code] (entries : List (Code × HostStage Name Key Value Code Error))
    (seeds : List Code) : List (Code × HostStage Name Key Value Code Error) :=
  let keep := reachableLabels (toStageNodes entries) seeds
  entries.filter (fun p => p.1 ∈ keep)

private theorem find?_toStageNodes [DecidableEq Code]
    (entries : List (Code × HostStage Name Key Value Code Error)) (c : Code) :
    (toStageNodes entries).find? (fun p => p.1 == c) =
      (entries.find? (fun p => p.1 == c)).map (fun p => (p.1, p.2.toNode)) := by
  unfold toStageNodes
  rw [List.find?_map]
  rfl

/-- Exact one-step equivalence between kernel `StepEdge` on `evalHostProgram entries` and
`FiniteEdge` on `toStageNodes entries`. -/
theorem stepEdge_evalHostProgram_iff [DecidableEq Code]
    (entries : List (Code × HostStage Name Key Value Code Error)) (c c' : Code) :
    StepEdge (evalHostProgram entries) c c' ↔ FiniteEdge (toStageNodes entries) c c' := by
  constructor
  · rintro ⟨instr, hlp, hsucc⟩
    unfold evalHostProgram at hlp
    cases hf : entries.find? (fun p => p.1 == c) with
    | none => simp [hf] at hlp
    | some p =>
      rw [hf] at hlp
      have hinstr : p.2.toInstruction = instr := Option.some.inj hlp
      have hpc : p.1 = c := beq_iff_eq.mp (List.find?_some (p := fun q : Code × HostStage Name Key Value Code Error => q.1 == c) hf)
      refine ⟨p.2.toNode, ?_, ?_⟩
      · rw [find?_toStageNodes, hf]; simp [hpc]
      · subst hinstr
        rcases hsucc with ⟨_, hn⟩ | ⟨comp, hact, hentry⟩
        · left; exact hn
        · right
          simp only [HostStage.toNode, HostStage.toInstruction] at hact ⊢
          rw [hact]
          exact congrArg some hentry
  · rintro ⟨node, hfind, hsucc⟩
    rw [find?_toStageNodes] at hfind
    cases hf : entries.find? (fun p => p.1 == c) with
    | none => simp [hf] at hfind
    | some p =>
      rw [hf] at hfind
      have hpair := Option.some.inj hfind
      have hnode : p.2.toNode = node := congrArg Prod.snd hpair
      refine ⟨p.2.toInstruction, ?_, ?_⟩
      · unfold evalHostProgram; rw [hf]; rfl
      · subst hnode
        rcases hsucc with hn | he
        · left; exact ⟨Outcome.unit, hn⟩
        · right
          simp only [HostStage.toNode] at he
          cases hact : p.2.action with
          | instantiate comp =>
            rw [hact] at he
            exact ⟨comp, hact, Option.some.inj he⟩
          | unit => rw [hact] at he; cases he
          | provide _ _ => rw [hact] at he; cases he
          | operate _ _ => rw [hact] at he; cases he

/-- Exact bidirectional equivalence between kernel `Reachable` on `evalHostProgram entries`
and the executable `reachableLabels` function! -/
theorem reachable_evalHostProgram_iff_reachableLabels [DecidableEq Code]
    (entries : List (Code × HostStage Name Key Value Code Error))
    {seed : Code → Prop} {seeds : List Code}
    (seedEq : ∀ c, seed c ↔ c ∈ seeds) (c : Code) :
    Reachable (evalHostProgram entries) seed c ↔
      c ∈ reachableLabels (toStageNodes entries) seeds := by
  rw [mem_reachableLabels_iff]
  constructor
  · intro hr
    induction hr with
    | base hs => exact .base ((seedEq _).mp hs)
    | edge _ he ih => exact .edge ih ((stepEdge_evalHostProgram_iff entries _ _).mp he)
  · intro hr
    induction hr with
    | base hs => exact .base ((seedEq _).mpr hs)
    | edge _ he ih => exact .edge ih ((stepEdge_evalHostProgram_iff entries _ _).mpr he)

/-- Executable `gcHostStages` produces a live program pointwise identical to `prune`
with the executable `reachableLabels` predicate. -/
theorem evalHostProgram_gcHostStages [DecidableEq Code]
    (entries : List (Code × HostStage Name Key Value Code Error)) (seeds : List Code) :
    evalHostProgram (gcHostStages entries seeds) =
      prune (evalHostProgram entries) (fun c => c ∈ reachableLabels (toStageNodes entries) seeds) := by
  funext c
  unfold evalHostProgram gcHostStages prune
  dsimp only
  suffices h : ∀ (keep : List Code) (es : List (Code × HostStage Name Key Value Code Error)),
      Option.map (fun p => p.2.toInstruction)
        ((es.filter (fun p => decide (p.1 ∈ keep))).find? (fun p => p.1 == c)) =
      if c ∈ keep then Option.map (fun p => p.2.toInstruction) (es.find? (fun p => p.1 == c))
      else none by
    exact h (reachableLabels (toStageNodes entries) seeds) entries
  intro keep es
  induction es with
  | nil => simp
  | cons p ps ih =>
    by_cases hpc : p.1 = c
    · subst hpc
      by_cases hk : p.1 ∈ keep
      · simp [hk]
      · simp only [hk, decide_false, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
        simpa [hk] using ih
    · have hne : (p.1 == c) = false := beq_false_of_ne hpc
      by_cases hpk : p.1 ∈ keep
      · simp only [hpk, decide_true, List.filter_cons, ↓reduceIte, List.find?_cons, hne]
        exact ih
      · simp only [hpk, decide_false, List.filter_cons, Bool.false_eq_true, ↓reduceIte,
                   List.find?_cons, hne]
        exact ih

/-- Appending fresh stage labels (disjoint from existing entries) monotonically extends
`evalHostProgram`. -/
theorem evalHostProgram_append_extends [DecidableEq Code]
    (entries added : List (Code × HostStage Name Key Value Code Error)) :
    Extends (evalHostProgram entries) (evalHostProgram (entries ++ added)) := by
  intro c instr h
  unfold evalHostProgram at h ⊢
  cases hf : entries.find? (fun p => p.1 == c) with
  | none => simp [hf] at h
  | some p =>
    rw [hf] at h
    have happ : (entries ++ added).find? (fun q => q.1 == c) = some p := by
      induction entries with
      | nil => cases hf
      | cons x xs ih =>
        simp only [List.cons_append, List.find?_cons] at hf ⊢
        cases hxc : (x.1 == c)
        · simp only [hxc] at hf ⊢; exact ih hf
        · simp only [hxc] at hf ⊢; exact hf
    rw [happ]; exact h

end HostStageBridge

end CordisHost.Program
