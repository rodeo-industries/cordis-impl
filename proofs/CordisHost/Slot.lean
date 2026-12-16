/-!
Formal model and verified laws for Cordis host `Slot`s (`cordis.registry`).

Models the host's reversible layer container (`base`, `options`, `layers`, cached
`maxRank`, eager/delayed `computed`, and `errorRank`) and proves:
- Exact preservation of `SlotWF` (unique IDs, unique ranks, exact `maxRank`, cache
  soundness) across `makeSlot`, `addLayer` (including the O(1) tail-append fast path),
  and `removeLayer`.
- Fast-path cost bound: a clean tail append performs exactly 1 `applyLayer` step and
  0 replays of earlier layers.
- Fresh-ID inverse recovery: `removeLayer (addLayer s l) l.id` recovers the exact
  semantic layer set and `slotResult`.
- Distinct-ID commutation: adding two distinct ranked layers in either order (or
  commuting an add with a distinct remove) produces the exact same sorted fold and
  `slotResult`, even when user transforms do not commute.
- `:unmodifiable` invariance and kernel `:operate` decline.
-/
namespace CordisHost.Slot

/-- Structural layer rank `[order child-index]` (`-1` for parent, `0, 1, ...` for children). -/
abbrev Rank := Nat × Int

/-- Strict lexicographic ordering on `Rank`, matching Clojure `compare` on `[order child-index]`. -/
def rankLt (a b : Rank) : Bool :=
  (a.1 < b.1) || (a.1 == b.1 && a.2 < b.2)

theorem rankLt_irrefl (a : Rank) : rankLt a a = false := by
  simp [rankLt]

theorem rankLt_asymm {a b : Rank} (h : rankLt a b = true) : rankLt b a = false := by
  unfold rankLt at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
             Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h ⊢
  rcases h with h1 | ⟨h1, h2⟩
  · exact ⟨by omega, .inl (by omega)⟩
  · exact ⟨by omega, .inr (by omega)⟩

theorem rankLt_trans {a b c : Rank} (h1 : rankLt a b = true) (h2 : rankLt b c = true) :
    rankLt a c = true := by
  unfold rankLt at h1 h2 ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨e1.trans e2, by omega⟩

theorem rankLt_total {a b : Rank} (hne : a ≠ b) : rankLt a b = true ∨ rankLt b a = true := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  unfold rankLt
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  by_cases h1 : a1 < b1
  · exact .inl (.inl h1)
  · by_cases h2 : b1 < a1
    · exact .inr (.inl h2)
    · have eq1 : a1 = b1 := by omega
      have ne2 : a2 ≠ b2 := fun eq2 => hne (by rw [eq1, eq2])
      by_cases h3 : a2 < b2
      · exact .inl (.inr ⟨eq1, h3⟩)
      · exact .inr (.inr ⟨eq1.symm, by omega⟩)

/-- Entrypoint constraint options matching `cordis.registry/options-for`. -/
structure Options (Val : Type) where
  accepts : Val → Bool
  unmodifiable : Bool := false
  allowConstraintRewrite : Bool := false

/-- Layer transformation callback (partial: `none` models a thrown exception) plus optional
predicate rewrite (`some none` clears the predicate; `some (some p)` replaces it). -/
structure Layer (Id Val : Type) where
  id : Id
  rank : Rank
  transform : Val → Option Val
  replaceAccepts : Option (Option (Val → Bool)) := none

/-- Host validation error categories. -/
inductive LayerError where
  | unmodifiable
  | constraintRewriteDisabled
  | rejected
  | failed
  deriving DecidableEq, Repr

/-- Semantic outcome of evaluating a slot's layers: either a value with effective options,
or an error tagged with the exact failing layer's rank (`none` for base/unmodifiable errors). -/
inductive EvalResult (Val : Type) where
  | ok (value : Val) (effOptions : Options Val)
  | err (kind : LayerError) (errorRank : Option Rank)

/-- Cached slot computation: eager materialized result or deferred `delay`. -/
inductive SlotCache (Val : Type) where
  | eager (res : EvalResult Val)
  | delayed

/-- Reversible slot stored in a `cordis.core` fiber's `:table`. -/
structure Slot (Id Val : Type) where
  base : Val
  options : Options Val
  layers : List (Layer Id Val)
  maxRank : Option Rank
  cache : SlotCache Val

section Evaluation

variable {Id Val : Type}

/-- Default acceptance predicate when a rewrite clears `:accepts?` with `nil`. -/
def defaultAccepts : Val → Bool := fun _ => true

/-- Execute one layer against `(value, options)`, returning either the updated
`(value, effOptions)` or a ranked `LayerError`. -/
def applyLayer (opts : Options Val) (v : Val) (l : Layer Id Val) : EvalResult Val :=
  match l.replaceAccepts with
  | some newPred =>
    if !opts.allowConstraintRewrite then
      .err .constraintRewriteDisabled (some l.rank)
    else
      let opts' := { opts with accepts := newPred.getD defaultAccepts }
      match l.transform v with
      | none => .err .failed (some l.rank)
      | some v' =>
        if opts'.accepts v' then .ok v' opts' else .err .rejected (some l.rank)
  | none =>
    match l.transform v with
    | none => .err .failed (some l.rank)
    | some v' =>
      if opts.accepts v' then .ok v' opts else .err .rejected (some l.rank)

/-- Insert a layer into a rank-sorted list. -/
def insertSorted (l : Layer Id Val) : List (Layer Id Val) → List (Layer Id Val)
  | [] => [l]
  | x :: xs => if rankLt l.rank x.rank then l :: x :: xs else x :: insertSorted l xs

/-- Canonical rank-sorted ordering of layers (`ordered-layers`). -/
def sortLayers : List (Layer Id Val) → List (Layer Id Val)
  | [] => []
  | x :: xs => insertSorted x (sortLayers xs)

/-- Fold a rank-ordered list of layers from `(value, options)`, stopping at the first error. -/
def evalOrdered (opts : Options Val) (v : Val) : List (Layer Id Val) → EvalResult Val
  | [] => .ok v opts
  | l :: ls =>
    match applyLayer opts v l with
    | .ok v' opts' => evalOrdered opts' v' ls
    | .err k r => .err k r

/-- Full slot recomputation from `base` and `options` (`recompute-slot-result`). -/
def recomputeSlot (base : Val) (opts : Options Val) (layers : List (Layer Id Val)) : EvalResult Val :=
  if opts.unmodifiable && !layers.isEmpty then
    .err .unmodifiable none
  else if !opts.accepts base then
    .err .rejected none
  else
    evalOrdered opts base (sortLayers layers)

/-- Force the cached result (materializing a `delayed` slot via `recomputeSlot`). -/
def slotResult (s : Slot Id Val) : EvalResult Val :=
  match s.cache with
  | .eager res => res
  | .delayed => recomputeSlot s.base s.options s.layers

/-- Construct an empty slot from a validated base value (`make-slot`). -/
def makeSlot (base : Val) (opts : Options Val) : Slot Id Val :=
  { base := base, options := opts, layers := [], maxRank := none, cache := .eager (.ok base opts) }

/-- Maximum rank among a list of layers (`none` iff empty). -/
def maxRankOf : List (Layer Id Val) → Option Rank
  | [] => none
  | l :: ls =>
    match maxRankOf ls with
    | none => some l.rank
    | some m => some (if rankLt m l.rank then l.rank else m)

/-- True iff `r` is strictly greater than `maxRank` (or `maxRank = none`). -/
def isTailRank (maxRank : Option Rank) (r : Rank) : Bool :=
  match maxRank with
  | none => true
  | some m => rankLt m r

/-- Replace or append a layer by ID in a layer list (modeling `(assoc layers (:id layer) layer)`). -/
def putLayer [DecidableEq Id] (layers : List (Layer Id Val)) (l : Layer Id Val) : List (Layer Id Val) :=
  match layers with
  | [] => [l]
  | x :: xs => if x.id == l.id then l :: xs else x :: putLayer xs l

/-- Remove a layer by ID from a layer list (modeling `(dissoc layers layer-id)`). -/
def eraseLayer [DecidableEq Id] (layers : List (Layer Id Val)) (lid : Id) : List (Layer Id Val) :=
  layers.filter (fun x => x.id != lid)

/-- Add a layer to a slot (`add-layer-to-slot`), returning BOTH the updated slot and the
exact number of `applyLayer` invocations performed by this call (`1` on the O(1) clean
tail-append fast path, `0` when deferred to a `delay`). -/
def addLayerWithCost [DecidableEq Id] (s : Slot Id Val) (l : Layer Id Val) : Slot Id Val × Nat :=
  let tail := isTailRank s.maxRank l.rank
  let nextLayers := putLayer s.layers l
  let nextMax := if tail then some l.rank else s.maxRank
  match s.cache with
  | .eager (.ok v eff) =>
    if tail then
      ({ s with layers := nextLayers, maxRank := nextMax, cache := .eager (applyLayer eff v l) }, 1)
    else
      ({ s with layers := nextLayers, maxRank := nextMax, cache := .delayed }, 0)
  | _ =>
    ({ s with layers := nextLayers, maxRank := nextMax, cache := .delayed }, 0)

/-- Add a layer to a slot (`add-layer-to-slot`), defined directly as the slot returned by
`addLayerWithCost`. -/
def addLayer [DecidableEq Id] (s : Slot Id Val) (l : Layer Id Val) : Slot Id Val :=
  (addLayerWithCost s l).1

/-- Remove a layer from a slot (`remove-layer-from-slot`), recomputing `maxRank` only when
the removed layer held `s.maxRank`. -/
def removeLayer [DecidableEq Id] (s : Slot Id Val) (lid : Id) : Slot Id Val :=
  let removed := s.layers.find? (fun x => x.id == lid)
  let nextLayers := eraseLayer s.layers lid
  let nextMax :=
    if nextLayers.isEmpty then none
    else match removed, s.maxRank with
      | some r, some m => if r.rank == m then maxRankOf nextLayers else some m
      | _, m => m
  let nextCache :=
    if nextLayers.isEmpty then .eager (.ok s.base s.options) else .delayed
  { s with layers := nextLayers, maxRank := nextMax, cache := nextCache }

/-- Kernel `:operate` callback for a layer (`layer-op`): declines on `:unmodifiable` slots;
otherwise applies `addLayer` and returns the reversible `removeLayer` undo closure. -/
def layerOp [DecidableEq Id] (l : Layer Id Val) (s : Slot Id Val) :
    Option (Slot Id Val × (Slot Id Val → Slot Id Val)) :=
  if s.options.unmodifiable then none
  else some (addLayer s l, fun cur => removeLayer cur l.id)

end Evaluation

section SortingAndMaxRank

variable {Id Val : Type}

/-- Predicate stating a list of layers is strictly ascending in `rankLt`. -/
def StrictlySorted : List (Layer Id Val) → Prop
  | [] => True
  | [_] => True
  | x :: y :: xs => rankLt x.rank y.rank = true ∧ StrictlySorted (y :: xs)

/-- Pairwise distinct layer ranks. -/
def DistinctRanks (ls : List (Layer Id Val)) : Prop :=
  ls.Pairwise (fun a b => a.rank ≠ b.rank)

/-- Pairwise distinct layer IDs. -/
def DistinctIds (ls : List (Layer Id Val)) : Prop :=
  ls.Pairwise (fun a b => a.id ≠ b.id)

private theorem mem_insertSorted {l x : Layer Id Val} {ls : List (Layer Id Val)} :
    x ∈ insertSorted l ls ↔ x = l ∨ x ∈ ls := by
  induction ls with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact .inr (.inl rfl)
        · exact .inl rfl
        · exact .inr (.inr h)
      · rintro (rfl | rfl | h)
        · exact .inr (.inl rfl)
        · exact .inl rfl
        · exact .inr (.inr h)

theorem mem_sortLayers {x : Layer Id Val} {ls : List (Layer Id Val)} :
    x ∈ sortLayers ls ↔ x ∈ ls := by
  induction ls with
  | nil => simp [sortLayers]
  | cons y ys ih =>
    simp only [sortLayers, mem_insertSorted, List.mem_cons, ih]

private theorem insertSorted_sorted {l : Layer Id Val} {ls : List (Layer Id Val)}
    (hs : StrictlySorted ls) (fresh : ∀ y ∈ ls, l.rank ≠ y.rank) :
    StrictlySorted (insertSorted l ls) := by
  induction ls with
  | nil => trivial
  | cons y ys ih =>
    unfold insertSorted
    by_cases hlt : rankLt l.rank y.rank = true
    · simp only [if_pos hlt]
      exact ⟨hlt, hs⟩
    · simp only [if_neg hlt]
      have hgt : rankLt y.rank l.rank = true := by
        rcases rankLt_total (fresh y (.head ys)) with h | h
        · exact False.elim (hlt h)
        · exact h
      cases ys with
      | nil => exact ⟨hgt, trivial⟩
      | cons z zs =>
        obtain ⟨hyz, hzs⟩ := hs
        have ih' := ih hzs (fun w hw => fresh w (.tail y hw))
        unfold insertSorted at ih' ⊢
        by_cases hlz : rankLt l.rank z.rank = true
        · simp only [if_pos hlz] at ih' ⊢
          exact ⟨hgt, ih'⟩
        · simp only [if_neg hlz] at ih' ⊢
          exact ⟨hyz, ih'⟩

theorem sortLayers_sorted {ls : List (Layer Id Val)} (hd : DistinctRanks ls) :
    StrictlySorted (sortLayers ls) := by
  induction ls with
  | nil => trivial
  | cons x xs ih =>
    unfold DistinctRanks at hd
    rw [List.pairwise_cons] at hd
    exact insertSorted_sorted (ih hd.2) (fun y hy => hd.1 y (mem_sortLayers.mp hy))

private theorem strictlySorted_head_lt {x y : Layer Id Val} {xs : List (Layer Id Val)}
    (hs : StrictlySorted (x :: xs)) (hy : y ∈ xs) : rankLt x.rank y.rank = true := by
  induction xs generalizing x with
  | nil => cases hy
  | cons z zs ih =>
    obtain ⟨hxz, hzs⟩ := hs
    cases hy with
    | head => exact hxz
    | tail _ hmem => exact rankLt_trans hxz (ih hzs hmem)

/-- Two strictly sorted lists with the exact same elements are literally equal. -/
theorem strictlySorted_eq_of_mem_iff {xs ys : List (Layer Id Val)}
    (hx : StrictlySorted xs) (hy : StrictlySorted ys)
    (same : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ => exact False.elim ((same y).mpr (.head _) |> List.not_mem_nil)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim ((same x).mp (.head _) |> List.not_mem_nil)
    | cons y ys =>
      have hxy : x = y := by
        rcases List.mem_cons.mp ((same x).mp (.head _)) with rfl | hxInYs
        · rfl
        · rcases List.mem_cons.mp ((same y).mpr (.head _)) with rfl | hyInXs
          · rfl
          · have h1 := strictlySorted_head_lt hx hyInXs
            have h2 := strictlySorted_head_lt hy hxInYs
            rw [rankLt_asymm h1] at h2
            cases h2
      subst hxy
      congr 1
      have hx' : StrictlySorted xs := by cases xs with | nil => trivial | cons _ _ => exact hx.2
      have hy' : StrictlySorted ys := by cases ys with | nil => trivial | cons _ _ => exact hy.2
      apply ih hx' hy'
      intro z
      constructor
      · intro hz
        have ne : z ≠ x := fun eq => by
          subst eq
          have h := strictlySorted_head_lt hx hz
          rw [rankLt_irrefl] at h
          cases h
        rcases List.mem_cons.mp ((same z).mp (.tail x hz)) with rfl | hmem
        · exact False.elim (ne rfl)
        · exact hmem
      · intro hz
        have ne : z ≠ x := fun eq => by
          subst eq
          have h := strictlySorted_head_lt hy hz
          rw [rankLt_irrefl] at h
          cases h
        rcases List.mem_cons.mp ((same z).mpr (.tail x hz)) with rfl | hmem
        · exact False.elim (ne rfl)
        · exact hmem

/-- `sortLayers` depends ONLY on the set of layers when ranks are distinct. -/
theorem sortLayers_eq_of_mem_iff {xs ys : List (Layer Id Val)}
    (dx : DistinctRanks xs) (dy : DistinctRanks ys)
    (same : ∀ z, z ∈ xs ↔ z ∈ ys) : sortLayers xs = sortLayers ys :=
  strictlySorted_eq_of_mem_iff (sortLayers_sorted dx) (sortLayers_sorted dy)
    (fun z => by rw [mem_sortLayers, mem_sortLayers, same])

/-- Appending a layer strictly larger than every existing layer places it at the tail of `sortLayers`. -/
theorem insertSorted_append_of_gt {l : Layer Id Val} {ls : List (Layer Id Val)}
    (hgt : ∀ x ∈ ls, rankLt x.rank l.rank = true) :
    insertSorted l ls = ls ++ [l] := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    unfold insertSorted
    have hnot : rankLt l.rank x.rank = false := rankLt_asymm (hgt x (.head xs))
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, List.cons_append]
    rw [ih (fun y hy => hgt y (.tail x hy))]

theorem maxRankOf_eq_none_iff (ls : List (Layer Id Val)) :
    maxRankOf ls = none ↔ ls = [] := by
  cases ls with
  | nil => simp [maxRankOf]
  | cons x xs =>
    simp only [maxRankOf, reduceCtorEq, iff_false]
    cases maxRankOf xs <;> simp

theorem maxRankOf_ge {ls : List (Layer Id Val)} {m : Rank}
    (hm : maxRankOf ls = some m) :
    (∃ l ∈ ls, l.rank = m) ∧ ∀ x ∈ ls, x.rank = m ∨ rankLt x.rank m = true := by
  induction ls generalizing m with
  | nil => simp [maxRankOf] at hm
  | cons x xs ih =>
    simp only [maxRankOf] at hm
    cases hxs : maxRankOf xs with
    | none =>
      rw [hxs] at hm
      have rfl_m : x.rank = m := Option.some.inj hm
      subst rfl_m
      have hnil : xs = [] := (maxRankOf_eq_none_iff xs).mp hxs
      subst hnil
      refine ⟨⟨x, .head _, rfl⟩, fun y hy => ?_⟩
      cases hy with
      | head => exact .inl rfl
      | tail _ h => cases h
    | some m' =>
      rw [hxs] at hm
      obtain ⟨⟨w, hw, hwm'⟩, hle⟩ := ih hxs
      have hm' := Option.some.inj hm
      by_cases hlt : rankLt m' x.rank = true
      · simp only [if_pos hlt] at hm'
        subst hm'
        refine ⟨⟨x, .head _, rfl⟩, fun y hy => ?_⟩
        cases hy with
        | head => exact .inl rfl
        | tail _ hmem =>
          rcases hle y hmem with rfl | hylt
          · exact .inr hlt
          · exact .inr (rankLt_trans hylt hlt)
      · simp only [if_neg hlt] at hm'
        subst hm'
        refine ⟨⟨w, .tail x hw, hwm'⟩, fun y hy => ?_⟩
        cases hy with
        | head =>
          by_cases heq : x.rank = m'
          · exact .inl heq
          · rcases rankLt_total heq with h | h
            · exact .inr h
            · exact False.elim (hlt h)
        | tail _ hmem => exact hle y hmem

theorem isTailRank_gt_all {ls : List (Layer Id Val)} {r : Rank}
    (htail : isTailRank (maxRankOf ls) r = true) :
    ∀ x ∈ ls, rankLt x.rank r = true := by
  cases hm : maxRankOf ls with
  | none =>
    have hnil := (maxRankOf_eq_none_iff ls).mp hm
    subst hnil
    intro _ h; cases h
  | some m =>
    rw [hm] at htail
    simp only [isTailRank] at htail
    obtain ⟨_, hle⟩ := maxRankOf_ge hm
    intro x hx
    rcases hle x hx with rfl | hlt
    · exact htail
    · exact rankLt_trans hlt htail

theorem evalOrdered_append (opts : Options Val) (v : Val)
    (xs ys : List (Layer Id Val)) :
    evalOrdered opts v (xs ++ ys) =
      match evalOrdered opts v xs with
      | .ok v' opts' => evalOrdered opts' v' ys
      | .err k r => .err k r := by
  induction xs generalizing opts v with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, evalOrdered]
    cases applyLayer opts v x with
    | ok v' opts' => exact ih opts' v'
    | err k r => rfl

end SortingAndMaxRank

section HostSlotLaws

variable {Id Val : Type} [DecidableEq Id]

/-- Well-formedness invariant maintained by all host `Slot` operations. -/
structure SlotWF (s : Slot Id Val) : Prop where
  nodupIds : DistinctIds s.layers
  nodupRanks : DistinctRanks s.layers
  maxRankEq : s.maxRank = maxRankOf s.layers
  cacheSound : ∀ res, s.cache = .eager res → res = recomputeSlot s.base s.options s.layers
  baseAccepted : s.options.accepts s.base = true

omit [DecidableEq Id] in
/-- `slotResult` always equals full `recomputeSlot` on any well-formed slot. -/
theorem slotResult_eq_recompute {s : Slot Id Val} (wf : SlotWF s) :
    slotResult s = recomputeSlot s.base s.options s.layers := by
  cases hc : s.cache with
  | delayed => simp [slotResult, hc]
  | eager res => simpa [slotResult, hc] using wf.cacheSound res hc

omit [DecidableEq Id] in
/-- `makeSlot` produces a well-formed slot whenever `base` satisfies `opts.accepts`. -/
theorem makeSlot_wf {base : Val} {opts : Options Val} (hacc : opts.accepts base = true) :
    SlotWF (makeSlot base opts : Slot Id Val) := by
  refine ⟨.nil, .nil, rfl, ?_, hacc⟩
  intro res h
  cases h
  simp [makeSlot, recomputeSlot, sortLayers, evalOrdered, hacc]

@[simp] theorem addLayer_base (s : Slot Id Val) (l : Layer Id Val) :
    (addLayer s l).base = s.base := by
  unfold addLayer addLayerWithCost; dsimp only
  cases s.cache with
  | delayed => rfl
  | eager res =>
    cases res with
    | err _ _ => rfl
    | ok _ _ => by_cases h : isTailRank s.maxRank l.rank = true <;> simp [h]

@[simp] theorem addLayer_options (s : Slot Id Val) (l : Layer Id Val) :
    (addLayer s l).options = s.options := by
  unfold addLayer addLayerWithCost; dsimp only
  cases s.cache with
  | delayed => rfl
  | eager res =>
    cases res with
    | err _ _ => rfl
    | ok _ _ => by_cases h : isTailRank s.maxRank l.rank = true <;> simp [h]

@[simp] theorem addLayer_layers (s : Slot Id Val) (l : Layer Id Val) :
    (addLayer s l).layers = putLayer s.layers l := by
  unfold addLayer addLayerWithCost; dsimp only
  cases s.cache with
  | delayed => rfl
  | eager res =>
    cases res with
    | err _ _ => rfl
    | ok _ _ => by_cases h : isTailRank s.maxRank l.rank = true <;> simp [h]

@[simp] theorem removeLayer_base (s : Slot Id Val) (lid : Id) :
    (removeLayer s lid).base = s.base := rfl

@[simp] theorem removeLayer_options (s : Slot Id Val) (lid : Id) :
    (removeLayer s lid).options = s.options := rfl

@[simp] theorem removeLayer_layers (s : Slot Id Val) (lid : Id) :
    (removeLayer s lid).layers = eraseLayer s.layers lid := rfl

private theorem putLayer_fresh {ls : List (Layer Id Val)} {l : Layer Id Val}
    (fresh : ∀ x ∈ ls, x.id ≠ l.id) :
    putLayer ls l = ls ++ [l] := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    unfold putLayer
    have hne : (x.id == l.id) = false := beq_false_of_ne (fresh x (.head xs))
    simp only [hne, Bool.false_eq_true, ↓reduceIte, List.cons_append]
    rw [ih (fun y hy => fresh y (.tail x hy))]

private theorem pairwise_append_singleton {α : Type} {R : α → α → Prop} {xs : List α} {a : α}
    (hxs : xs.Pairwise R) (ha : ∀ x ∈ xs, R x a) : (xs ++ [a]).Pairwise R := by
  induction xs with
  | nil => exact List.pairwise_singleton R a
  | cons x xs ih =>
    rw [List.pairwise_cons] at hxs
    simp only [List.cons_append, List.pairwise_cons]
    refine ⟨?_, ih hxs.2 (fun y hy => ha y (.tail x hy))⟩
    intro y hy
    rcases List.mem_append.mp hy with h1 | h2
    · exact hxs.1 y h1
    · rcases List.mem_singleton.mp h2 with rfl
      exact ha x (.head xs)

omit [DecidableEq Id] in
private theorem maxRankOf_append_singleton (ls : List (Layer Id Val)) (l : Layer Id Val) :
    maxRankOf (ls ++ [l]) =
      if isTailRank (maxRankOf ls) l.rank then some l.rank else maxRankOf ls := by
  induction ls with
  | nil => simp [maxRankOf, isTailRank]
  | cons x xs ih =>
    simp only [List.cons_append, maxRankOf, ih]
    cases hm : maxRankOf xs with
    | none =>
      simp only [isTailRank, ↓reduceIte]
      by_cases hlt : rankLt x.rank l.rank = true
      · simp [hlt, rankLt_asymm hlt]
      · by_cases heq : l.rank = x.rank
        · simp [heq, rankLt_irrefl]
        · rcases rankLt_total heq with h | h
          · simp [h, hlt]
          · exact False.elim (hlt h)
    | some m =>
      simp only [isTailRank]
      by_cases h1 : rankLt m l.rank = true <;> by_cases h2 : rankLt m x.rank = true
      · simp only [if_pos h1, if_pos h2]
        by_cases h3 : rankLt x.rank l.rank = true
        · simp [rankLt_asymm h3, h3]
        · by_cases heq : l.rank = x.rank
          · simp [heq, rankLt_irrefl]
          · rcases rankLt_total heq with h4 | h4
            · simp [h4, h3]
            · exact False.elim (h3 h4)
      · simp only [if_pos h1, if_neg h2]
        have hxl : rankLt l.rank x.rank = false := by
          by_cases heq : m = x.rank
          · rw [← heq]; exact rankLt_asymm h1
          · rcases rankLt_total heq with h | h
            · exact False.elim (h2 h)
            · exact rankLt_asymm (rankLt_trans h h1)
        simp [hxl]
      · simp only [if_neg h1, if_pos h2]
        have hxl : rankLt x.rank l.rank = false := by
          by_cases heq : m = l.rank
          · rw [← heq]; exact rankLt_asymm h2
          · rcases rankLt_total heq with h | h
            · exact False.elim (h1 h)
            · exact rankLt_asymm (rankLt_trans h h2)
        simp [hxl]
      · simp only [if_neg h1, if_neg h2]

/-- Adding a fresh layer (unique ID and unique rank) to a modifiable well-formed slot
preserves `SlotWF`, proving exactness of the O(1) tail-append fast path. -/
theorem addLayer_wf {s : Slot Id Val} {l : Layer Id Val}
    (wf : SlotWF s)
    (hmod : s.options.unmodifiable = false)
    (freshId : ∀ x ∈ s.layers, x.id ≠ l.id)
    (freshRank : ∀ x ∈ s.layers, x.rank ≠ l.rank) :
    SlotWF (addLayer s l) := by
  have hput : putLayer s.layers l = s.layers ++ [l] := putLayer_fresh freshId
  have hids : DistinctIds (putLayer s.layers l) := by
    rw [hput]; exact pairwise_append_singleton wf.nodupIds freshId
  have hranks : DistinctRanks (putLayer s.layers l) := by
    rw [hput]; exact pairwise_append_singleton wf.nodupRanks freshRank
  have hmax : (if isTailRank s.maxRank l.rank then some l.rank else s.maxRank) =
      maxRankOf (putLayer s.layers l) := by
    rw [hput, maxRankOf_append_singleton, wf.maxRankEq]
  unfold addLayer addLayerWithCost
  dsimp only
  cases hc : s.cache with
  | delayed =>
    refine ⟨hids, hranks, hmax, ?_, wf.baseAccepted⟩
    intro _ h; cases h
  | eager res =>
    cases res with
    | err k r =>
      refine ⟨hids, hranks, hmax, ?_, wf.baseAccepted⟩
      intro _ h; cases h
    | ok v eff =>
      by_cases htail : isTailRank s.maxRank l.rank = true
      · simp only [if_pos htail]
        refine ⟨hids, hranks, by simpa [htail] using hmax, ?_, wf.baseAccepted⟩
        intro res' hres'
        have rfl_res : res' = applyLayer eff v l := by cases hres'; rfl
        subst rfl_res
        have hprev : EvalResult.ok v eff = recomputeSlot s.base s.options s.layers :=
          wf.cacheSound (.ok v eff) hc
        have hprevEval : evalOrdered s.options s.base (sortLayers s.layers) = .ok v eff := by
          simpa [recomputeSlot, hmod, wf.baseAccepted] using hprev.symm
        have hgt : ∀ x ∈ sortLayers s.layers, rankLt x.rank l.rank = true := by
          intro x hx
          exact isTailRank_gt_all (wf.maxRankEq ▸ htail) x (mem_sortLayers.mp hx)
        have hsort : sortLayers (putLayer s.layers l) = sortLayers s.layers ++ [l] := by
          rw [hput]
          have hd1 : DistinctRanks (s.layers ++ [l]) := by rw [← hput]; exact hranks
          have hd2 : DistinctRanks (l :: s.layers) :=
            List.pairwise_cons.mpr ⟨fun y hy => (freshRank y hy).symm, wf.nodupRanks⟩
          have hsame : ∀ z, z ∈ s.layers ++ [l] ↔ z ∈ l :: s.layers := by
            intro z; simp [List.mem_append, List.mem_cons, or_comm]
          rw [sortLayers_eq_of_mem_iff hd1 hd2 hsame]
          exact insertSorted_append_of_gt hgt
        simp only [recomputeSlot, hmod, wf.baseAccepted, Bool.false_and, Bool.false_eq_true,
                   ↓reduceIte, Bool.not_true, hsort, evalOrdered_append, hprevEval]
        cases ha : applyLayer eff v l <;> simp [evalOrdered, ha]
      · simp only [if_neg htail]
        refine ⟨hids, hranks, by simpa [htail] using hmax, ?_, wf.baseAccepted⟩
        intro _ h; cases h

/-- Materialize a potentially delayed slot into an eager cached slot (modeling Clojure
forcing a `delay`, after which `(realized? computed)` becomes true and subsequent tail
appends take the fast path). -/
def forceSlot (s : Slot Id Val) : Slot Id Val :=
  { s with cache := .eager (slotResult s) }

omit [DecidableEq Id] in
/-- Forcing a well-formed slot preserves `SlotWF` and `slotResult`. -/
theorem forceSlot_wf {s : Slot Id Val} (wf : SlotWF s) :
    SlotWF (forceSlot s) ∧ slotResult (forceSlot s) = slotResult s := by
  refine ⟨⟨wf.nodupIds, wf.nodupRanks, wf.maxRankEq, ?_, wf.baseAccepted⟩, ?_⟩
  · intro res hres
    cases hres
    exact slotResult_eq_recompute wf
  · rfl

/-- Fast-path cost theorem: on a clean eager slot, `addLayerWithCost` itself performs
exactly 1 `applyLayer` step (0 replays of earlier layers) and returns an eager slot. -/
theorem addLayer_tail_cost {s : Slot Id Val} {l : Layer Id Val} {v : Val} {eff : Options Val}
    (hc : s.cache = .eager (.ok v eff)) (htail : isTailRank s.maxRank l.rank = true) :
    (addLayerWithCost s l).2 = 1 ∧
      (addLayerWithCost s l).1.cache = .eager (applyLayer eff v l) := by
  simp [addLayerWithCost, hc, htail]

/-- Forcing a clean delayed slot restores the 1-apply eager tail-append fast path directly
in `addLayerWithCost`. -/
theorem addLayer_tail_cost_after_force {s : Slot Id Val} {l : Layer Id Val}
    {v : Val} {eff : Options Val}
    (hok : slotResult s = .ok v eff) (htail : isTailRank s.maxRank l.rank = true) :
    (addLayerWithCost (forceSlot s) l).2 = 1 ∧
      (addLayerWithCost (forceSlot s) l).1.cache = .eager (applyLayer eff v l) := by
  simp [addLayerWithCost, forceSlot, hok, htail]

omit [DecidableEq Id] in
private theorem distinctIds_eq {ls : List (Layer Id Val)} (hd : DistinctIds ls)
    {a b : Layer Id Val} (ha : a ∈ ls) (hb : b ∈ ls) (hab : a.id = b.id) : a = b := by
  induction ls with
  | nil => cases ha
  | cons z zs ih =>
    unfold DistinctIds at hd
    rw [List.pairwise_cons] at hd
    rcases List.mem_cons.mp ha with rfl | haz
    · rcases List.mem_cons.mp hb with rfl | hbz
      · rfl
      · exact False.elim (hd.1 b hbz hab)
    · rcases List.mem_cons.mp hb with rfl | hbz
      · exact False.elim (hd.1 a haz hab.symm)
      · exact ih hd.2 haz hbz

/-- Removing a layer preserves `SlotWF` (including exact `maxRank` maintenance). -/
theorem removeLayer_wf {s : Slot Id Val} (wf : SlotWF s) (lid : Id) :
    SlotWF (removeLayer s lid) := by
  have hids : DistinctIds (eraseLayer s.layers lid) := wf.nodupIds.filter _
  have hranks : DistinctRanks (eraseLayer s.layers lid) := wf.nodupRanks.filter _
  have hmax : (removeLayer s lid).maxRank = maxRankOf (eraseLayer s.layers lid) := by
    unfold removeLayer
    dsimp only
    by_cases hemp : (eraseLayer s.layers lid).isEmpty = true
    · simp only [if_pos hemp]
      have hnil : eraseLayer s.layers lid = [] := List.isEmpty_iff.mp hemp
      rw [hnil]; rfl
    · simp only [if_neg hemp]
      cases hfind : s.layers.find? (fun x => x.id == lid) with
      | none =>
        have hkeep : eraseLayer s.layers lid = s.layers := by
          unfold eraseLayer
          apply List.filter_eq_self.mpr
          intro a ha
          have hne : (a.id == lid) = false := by
            cases heq : (a.id == lid) with
            | false => rfl
            | true =>
              have hsome := List.find?_eq_none.mp hfind a ha
              rw [heq] at hsome; exact False.elim (hsome rfl)
          simp [bne, hne]
        rw [hkeep, wf.maxRankEq]
      | some r =>
        cases hm : s.maxRank with
        | none =>
          have hnil := (maxRankOf_eq_none_iff s.layers).mp (wf.maxRankEq ▸ hm)
          rw [hnil] at hfind; cases hfind
        | some m =>
          by_cases hrm : (r.rank == m) = true
          · simp [hrm]
          · simp only [if_neg hrm]
            have hm' : maxRankOf s.layers = some m := wf.maxRankEq ▸ hm
            obtain ⟨⟨w, hw, hwm⟩, hle⟩ := maxRankOf_ge hm'
            have hrMem : r ∈ s.layers := List.mem_of_find?_eq_some hfind
            have hrNeM : r.rank ≠ m := fun eq => hrm (beq_iff_eq.mpr eq)
            have hwNeR : w.id ≠ lid := by
              intro hwid
              have hreq : r.id = lid := beq_iff_eq.mp (List.find?_some (p := fun (x : Layer Id Val) => x.id == lid) hfind)
              have heq : w = r := distinctIds_eq wf.nodupIds hw hrMem (hwid.trans hreq.symm)
              exact hrNeM (heq ▸ hwm)
            have hwIn : w ∈ eraseLayer s.layers lid :=
              List.mem_filter.mpr ⟨hw, bne_iff_ne.mpr hwNeR⟩
            cases hnext : maxRankOf (eraseLayer s.layers lid) with
            | none =>
              have hnil := (maxRankOf_eq_none_iff _).mp hnext
              rw [hnil] at hwIn; cases hwIn
            | some m2 =>
              obtain ⟨⟨w2, hw2, hw2m2⟩, hle2⟩ := maxRankOf_ge hnext
              have hw2In : w2 ∈ s.layers := (List.mem_filter.mp hw2).1
              have eqm : m = m2 := by
                by_cases hne : m = m2
                · exact hne
                · rcases hle w2 hw2In with h1 | h1
                  · exact False.elim (hne (h1.symm.trans hw2m2))
                  · rcases hle2 w hwIn with h2 | h2
                    · exact False.elim (hne (hwm.symm.trans h2))
                    · rw [hwm] at h2; rw [hw2m2] at h1
                      rw [rankLt_asymm h1] at h2; cases h2
              exact congrArg some eqm
  refine ⟨hids, hranks, hmax, ?_, wf.baseAccepted⟩
  intro res hres
  unfold removeLayer at hres
  dsimp only at hres
  by_cases hemp : (eraseLayer s.layers lid).isEmpty = true
  · simp only [if_pos hemp] at hres
    cases hres
    have hnil : eraseLayer s.layers lid = [] := List.isEmpty_iff.mp hemp
    simp [recomputeSlot, hnil, sortLayers, evalOrdered, wf.baseAccepted]
  · simp only [if_neg hemp] at hres
    cases hres

/-- Fresh-ID inverse recovery: removing `l.id` right after adding a fresh layer `l`
recovers the exact original layer list and `slotResult`. -/
theorem removeLayer_addLayer_exact {s : Slot Id Val} {l : Layer Id Val}
    (wf : SlotWF s)
    (hmod : s.options.unmodifiable = false)
    (freshId : ∀ x ∈ s.layers, x.id ≠ l.id)
    (freshRank : ∀ x ∈ s.layers, x.rank ≠ l.rank) :
    (removeLayer (addLayer s l) l.id).layers = s.layers ∧
    slotResult (removeLayer (addLayer s l) l.id) = slotResult s := by
  have hwf1 := addLayer_wf wf hmod freshId freshRank
  have hwf2 := removeLayer_wf hwf1 l.id
  have hlayers : (removeLayer (addLayer s l) l.id).layers = s.layers := by
    simp only [removeLayer_layers, addLayer_layers, putLayer_fresh freshId, eraseLayer, List.filter_append]
    have h1 : s.layers.filter (fun x => x.id != l.id) = s.layers :=
      List.filter_eq_self.mpr (fun a ha => bne_iff_ne.mpr (freshId a ha))
    simp [h1]
  refine ⟨hlayers, ?_⟩
  rw [slotResult_eq_recompute hwf2, slotResult_eq_recompute wf]
  simp only [removeLayer_base, removeLayer_options, addLayer_base, addLayer_options, hlayers]

/-- Distinct ranked additions commute on `slotResult`, even when user transforms do not
commute (schedule confluence for fixed ranked attachments). -/
theorem addLayer_commute_distinct {s : Slot Id Val} {l₁ l₂ : Layer Id Val}
    (wf : SlotWF s)
    (hmod : s.options.unmodifiable = false)
    (id₁ : ∀ x ∈ s.layers, x.id ≠ l₁.id)
    (id₂ : ∀ x ∈ s.layers, x.id ≠ l₂.id)
    (id₁₂ : l₁.id ≠ l₂.id)
    (rk₁ : ∀ x ∈ s.layers, x.rank ≠ l₁.rank)
    (rk₂ : ∀ x ∈ s.layers, x.rank ≠ l₂.rank)
    (rk₁₂ : l₁.rank ≠ l₂.rank) :
    slotResult (addLayer (addLayer s l₁) l₂) = slotResult (addLayer (addLayer s l₂) l₁) := by
  have h1 : (addLayer s l₁).layers = s.layers ++ [l₁] := by rw [addLayer_layers, putLayer_fresh id₁]
  have h2 : (addLayer s l₂).layers = s.layers ++ [l₂] := by rw [addLayer_layers, putLayer_fresh id₂]
  have wf1 := addLayer_wf wf hmod id₁ rk₁
  have wf2 := addLayer_wf wf hmod id₂ rk₂
  have id₂' : ∀ x ∈ (addLayer s l₁).layers, x.id ≠ l₂.id := by
    rw [h1]; intro x hx
    rcases List.mem_append.mp hx with hm | hm
    · exact id₂ x hm
    · rcases List.mem_singleton.mp hm with rfl; exact id₁₂
  have rk₂' : ∀ x ∈ (addLayer s l₁).layers, x.rank ≠ l₂.rank := by
    rw [h1]; intro x hx
    rcases List.mem_append.mp hx with hm | hm
    · exact rk₂ x hm
    · rcases List.mem_singleton.mp hm with rfl; exact rk₁₂
  have id₁' : ∀ x ∈ (addLayer s l₂).layers, x.id ≠ l₁.id := by
    rw [h2]; intro x hx
    rcases List.mem_append.mp hx with hm | hm
    · exact id₁ x hm
    · rcases List.mem_singleton.mp hm with rfl; exact id₁₂.symm
  have rk₁' : ∀ x ∈ (addLayer s l₂).layers, x.rank ≠ l₁.rank := by
    rw [h2]; intro x hx
    rcases List.mem_append.mp hx with hm | hm
    · exact rk₁ x hm
    · rcases List.mem_singleton.mp hm with rfl; exact rk₁₂.symm
  have wf12 := addLayer_wf wf1 (by simp [hmod]) id₂' rk₂'
  have wf21 := addLayer_wf wf2 (by simp [hmod]) id₁' rk₁'
  rw [slotResult_eq_recompute wf12, slotResult_eq_recompute wf21]
  have h12 : (addLayer (addLayer s l₁) l₂).layers = s.layers ++ [l₁] ++ [l₂] := by
    rw [addLayer_layers, putLayer_fresh id₂', h1]
  have h21 : (addLayer (addLayer s l₂) l₁).layers = s.layers ++ [l₂] ++ [l₁] := by
    rw [addLayer_layers, putLayer_fresh id₁', h2]
  have hsort : sortLayers (addLayer (addLayer s l₁) l₂).layers =
      sortLayers (addLayer (addLayer s l₂) l₁).layers := by
    apply sortLayers_eq_of_mem_iff wf12.nodupRanks wf21.nodupRanks
    intro z
    rw [h12, h21]
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h | rfl) | rfl)
      · exact .inl (.inl h)
      · exact .inr rfl
      · exact .inl (.inr rfl)
    · rintro ((h | rfl) | rfl)
      · exact .inl (.inl h)
      · exact .inr rfl
      · exact .inl (.inr rfl)
  simp only [addLayer_base, addLayer_options]
  unfold recomputeSlot
  have hemp1 : (addLayer (addLayer s l₁) l₂).layers.isEmpty = false := by
    rw [h12]; cases s.layers <;> rfl
  have hemp2 : (addLayer (addLayer s l₂) l₁).layers.isEmpty = false := by
    rw [h21]; cases s.layers <;> rfl
  rw [hemp1, hemp2, hsort]

/-- Adding a fresh layer and removing a distinct layer ID commute on `slotResult`. -/
theorem add_remove_commute_distinct {s : Slot Id Val} {l : Layer Id Val} {lid : Id}
    (wf : SlotWF s)
    (hmod : s.options.unmodifiable = false)
    (freshId : ∀ x ∈ s.layers, x.id ≠ l.id)
    (freshRank : ∀ x ∈ s.layers, x.rank ≠ l.rank)
    (hne : l.id ≠ lid) :
    slotResult (removeLayer (addLayer s l) lid) = slotResult (addLayer (removeLayer s lid) l) := by
  have wfA := addLayer_wf wf hmod freshId freshRank
  have wfAR := removeLayer_wf wfA lid
  have wfR := removeLayer_wf wf lid
  have freshId' : ∀ x ∈ (removeLayer s lid).layers, x.id ≠ l.id :=
    fun x hx => freshId x (List.mem_filter.mp hx).1
  have freshRank' : ∀ x ∈ (removeLayer s lid).layers, x.rank ≠ l.rank :=
    fun x hx => freshRank x (List.mem_filter.mp hx).1
  have wfRA := addLayer_wf wfR hmod freshId' freshRank'
  have hAR : (removeLayer (addLayer s l) lid).layers = eraseLayer s.layers lid ++ [l] := by
    simp only [removeLayer_layers, addLayer_layers, putLayer_fresh freshId, eraseLayer, List.filter_append]
    simp [bne_iff_ne.mpr hne]
  have hRA : (addLayer (removeLayer s lid) l).layers = eraseLayer s.layers lid ++ [l] := by
    rw [addLayer_layers, putLayer_fresh freshId', removeLayer_layers]
  rw [slotResult_eq_recompute wfAR, slotResult_eq_recompute wfRA]
  simp only [removeLayer_base, removeLayer_options, addLayer_base, addLayer_options, hAR, hRA]

/-- `:unmodifiable` slots decline all kernel `:operate` callbacks (`layer-op`). -/
theorem unmodifiable_declines {s : Slot Id Val} {l : Layer Id Val}
    (hunmod : s.options.unmodifiable = true) :
    layerOp l s = none := by
  simp [layerOp, hunmod]

end HostSlotLaws

end CordisHost.Slot
