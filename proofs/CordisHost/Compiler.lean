import CordisHost.Slot

/-!
Compiler adequacy for Cordis plugin descriptors (`compile-plugin-fiber` vs
`descriptor-fiber-nodes` in `cordis.registry`).

Proves that the host's descriptor compiler produces the exact provisions,
requirements, layer ranks, distinct live layer IDs, preallocated child draws,
and finite linear stage chains that `Probe` (`deferred-min-ranks`), `Slot`, and
`Quiescence` reason about.
-/
namespace CordisHost.Compiler

open CordisHost.Slot

/-- Declarative child plugin specification (`:requires`, `:provides`, `:extends`).
Presence flags (`hasProvides`, `hasExtends`) distinguish `{:provides {}}` from omitted keys. -/
structure ChildSpec (Key : Type) where
  requires : List Key := []
  provides : List Key := []
  extendsKeys : List Key := []
  hasProvides : Bool := false
  hasExtends : Bool := false
  deriving DecidableEq, Repr

/-- Top-level plugin descriptor specification matching `cordis.registry`.
Presence/validity flags faithfully model `validate-plugin` (distinguishing omitted keys
from empty maps, non-keyword targets, and invalid callbacks such as `:transform nil`). -/
structure PluginSpec (Key : Type) where
  hasTarget : Bool := false
  target : Option Key := none
  hasTransform : Bool := false
  transformValid : Bool := true
  replaceAcceptsValid : Bool := true
  hasInstall : Bool := false
  installValid : Bool := true
  hasProvides : Bool := false
  hasExtends : Bool := false
  hasChildren : Bool := false
  childrenValid : Bool := true
  fieldsValid : Bool := true
  requires : List Key := []
  provides : List Key := []
  extendsKeys : List Key := []
  children : List (ChildSpec Key) := []
  deriving DecidableEq, Repr

/-- Attachment placement (`{}` vs `{:override target}` vs `{:override nil}`).
Separating `hasOverride` from `override` distinguishes omitted `:override` (valid)
from explicit `{:override nil}` (rejected by `effective-extends`). -/
structure Placement (Key : Type) where
  hasOverride : Bool := false
  override : Option Key := none
  deriving DecidableEq, Repr

/-- Effective optional override key (`none` whenever `:override` is omitted). -/
def Placement.effectiveOverride {Key : Type} (pl : Placement Key) : Option Key :=
  if pl.hasOverride then pl.override else none

section EffectivePlacement

variable {Key : Type} [DecidableEq Key]

/-- Placement validation matching `cordis.registry`'s target-keyword, override presence,
override-keyword, and duplicate-extension checks in `validate-plugin`, `effective-extends`,
`effective-child-extends`, and `remap-exts`. -/
def placementValid (p : PluginSpec Key) (pl : Placement Key) : Bool :=
  if p.hasTarget && p.target.isNone then
    false
  else if !pl.hasOverride then
    if p.hasTransform then
      match p.target with
      | some dt => !(dt ∈ p.extendsKeys)
      | none => false
    else true
  else
    match pl.override, p.target with
    | some ov, some dt =>
      let parentOk :=
        if p.hasTransform then !(ov ∈ p.extendsKeys)
        else if ov != dt && dt ∈ p.extendsKeys then !(ov ∈ p.extendsKeys)
        else true
      let childrenOk :=
        p.children.all (fun c =>
          if ov != dt && dt ∈ c.extendsKeys then !(ov ∈ c.extendsKeys) else true)
      parentOk && childrenOk
    | _, _ => false

/-- Remap `defaultTarget` to `override` in a list of extension target keys (`remap-exts`). -/
def remapExtKeys (exts : List Key) (defaultTarget override : Option Key) : List Key :=
  match defaultTarget, override with
  | some dt, some ov =>
    if ov != dt && dt ∈ exts then
      exts.map (fun k => if k == dt then ov else k)
    else exts
  | _, _ => exts

/-- Remap `defaultTarget` to `override` in `:requires` when `defaultTarget` is extended (`remap-reqs`). -/
def remapReqKeys (reqs exts : List Key) (defaultTarget override : Option Key) : List Key :=
  let baseReqs :=
    match defaultTarget, override with
    | some dt, some ov =>
      if ov != dt && dt ∈ reqs && dt ∈ exts then
        reqs.map (fun k => if k == dt then ov else k)
      else reqs
    | _, _ => reqs
  baseReqs ++ remapExtKeys exts defaultTarget override

/-- Check whether all elements of a list are pairwise distinct. -/
def listAllDistinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(x ∈ xs) && listAllDistinct xs

/-- Effective parent extension targets (`effective-extends`). -/
def effectiveExtends (p : PluginSpec Key) (pl : Placement Key) : List Key :=
  if p.hasTransform then
    match pl.effectiveOverride.orElse (fun _ => p.target) with
    | some t => p.extendsKeys ++ [t]
    | none => p.extendsKeys
  else if p.target.isSome then
    remapExtKeys p.extendsKeys p.target pl.effectiveOverride
  else
    p.extendsKeys

/-- Effective parent requirements (`effective-requires`). -/
def effectiveRequires (p : PluginSpec Key) (pl : Placement Key) : List Key :=
  if !p.hasTransform && p.target.isSome then
    remapReqKeys p.requires p.extendsKeys p.target pl.effectiveOverride
  else
    p.requires ++ effectiveExtends p pl

/-- Effective child extension targets (`effective-child-extends`), remapping `p.target`
for any descriptor declaring `:target` (declarative or mixed). -/
def effectiveChildExtends (p : PluginSpec Key) (c : ChildSpec Key) (pl : Placement Key) : List Key :=
  if p.target.isSome then
    remapExtKeys c.extendsKeys p.target pl.effectiveOverride
  else
    c.extendsKeys

/-- Effective child requirements (`effective-child-requires`). -/
def effectiveChildRequires (p : PluginSpec Key) (c : ChildSpec Key) (pl : Placement Key) : List Key :=
  if p.target.isSome then
    remapReqKeys c.requires c.extendsKeys p.target pl.effectiveOverride
  else
    c.requires ++ c.extendsKeys

/-- Full descriptor and placement validation matching `cordis.registry/validate-plugin`,
`effective-extends`, `effective-child-extends`, `remap-exts`, and `check-parent-owned-cycle!`.
Validates default-target rules BEFORE applying `:override`, rejecting e.g. a transform-target
plugin that duplicates its default target in `:extends` even under an override, or a
declarative-target plugin whose default target is not extended by parent or any child. -/
def descriptorValid (p : PluginSpec Key) (pl : Placement Key) : Bool :=
  let targetOk := !p.hasTarget || p.target.isSome
  let txTargetOk :=
    if p.hasTransform then
      match p.target with
      | some dt => p.hasTarget && p.transformValid && p.replaceAcceptsValid && !(dt ∈ p.extendsKeys)
      | none => false
    else true
  let installOk := !p.hasInstall || p.installValid
  let childrenShapeOk := !p.hasChildren || p.childrenValid
  let declTargetOk :=
    if p.hasTarget && !p.hasTransform then
      match p.target with
      | some dt => (dt ∈ p.extendsKeys) || p.children.any (fun c => dt ∈ c.extendsKeys)
      | none => false
    else true
  let nonEmptyOk :=
    p.hasTarget || p.hasTransform || p.hasProvides || !p.provides.isEmpty ||
    p.hasExtends || !p.extendsKeys.isEmpty || p.hasInstall || p.hasChildren || !p.children.isEmpty
  let overridableTarget : Option Key := if p.hasTarget then p.target else none
  let childrenFixedOk :=
    p.children.all (fun c =>
      let nonEmptyChild := c.hasProvides || !c.provides.isEmpty || c.hasExtends || !c.extendsKeys.isEmpty
      let rawReqs := c.requires ++ c.extendsKeys
      let fixedReqs :=
        match overridableTarget with
        | some dt => if dt ∈ c.extendsKeys then rawReqs.filter (· != dt) else rawReqs
        | none => rawReqs
      nonEmptyChild && c.provides.all (fun k => !(k ∈ fixedReqs)))
  let allProvs := p.provides ++ p.children.flatMap (·.provides)
  let provsDistinct := listAllDistinct allProvs
  let parentRawReqs := p.requires ++ p.extendsKeys
  let parentFixedReqs :=
    if p.hasTarget && !p.hasTransform then
      match p.target with
      | some dt => parentRawReqs.filter (· != dt)
      | none => parentRawReqs
    else parentRawReqs
  let parentFixedNoSelf := allProvs.all (fun k => !(k ∈ parentFixedReqs))
  let parentEffNoSelf := allProvs.all (fun k => !(k ∈ effectiveRequires p pl))
  p.fieldsValid && targetOk && txTargetOk && installOk && childrenShapeOk && declTargetOk &&
    nonEmptyOk && childrenFixedOk && provsDistinct && parentFixedNoSelf && parentEffNoSelf &&
    placementValid p pl

theorem effectiveExtends_subset_requires (p : PluginSpec Key) (pl : Placement Key)
    {k : Key} (hk : k ∈ effectiveExtends p pl) : k ∈ effectiveRequires p pl := by
  unfold effectiveRequires
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    unfold effectiveExtends at hk
    simp only [h.1, Bool.false_eq_true, ↓reduceIte, h.2] at hk
    exact List.mem_append_right _ hk
  · exact List.mem_append_right _ hk

theorem effectiveChildExtends_subset_requires (p : PluginSpec Key) (c : ChildSpec Key)
    (pl : Placement Key) {k : Key} (hk : k ∈ effectiveChildExtends p c pl) :
    k ∈ effectiveChildRequires p c pl := by
  unfold effectiveChildRequires
  unfold effectiveChildExtends at hk
  by_cases h : p.target.isSome = true
  · simp only [if_pos h] at hk ⊢
    exact List.mem_append_right _ hk
  · simp only [if_neg h] at hk ⊢
    exact List.mem_append_right _ hk

private theorem nodup_map_replace {xs : List Key} {dt ov : Key}
    (hnd : xs.Nodup) (hnot : ov ∉ xs) :
    (xs.map (fun k => if k == dt then ov else k)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hnot_x : ov ≠ x := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot_xs : ov ∉ xs := fun h => hnot (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 hnot_xs⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, heq⟩ := hmem
    by_cases hx : x = dt <;> by_cases hy' : y = dt
    · exact hnd.1 (hx.trans hy'.symm ▸ hy)
    · simp only [hx, hy', beq_self_eq_true, beq_iff_eq, ↓reduceIte] at heq
      exact hnot_xs (heq ▸ hy)
    · simp only [hx, hy', beq_self_eq_true, beq_iff_eq, ↓reduceIte] at heq
      exact hnot_x heq
    · simp only [hx, hy', beq_iff_eq, ↓reduceIte] at heq
      exact hnd.1 (heq ▸ hy)

/-- A valid placement preserves duplicate-free extension target lists for both the parent
and every declarative child (discharging intra-plugin duplicate-target freedom for
`Slot.DistinctIds` and `Slot.DistinctRanks`). -/
theorem placementValid_preserves_nodup_extends (p : PluginSpec Key) (pl : Placement Key)
    (hvalid : placementValid p pl = true)
    (hpnd : p.extendsKeys.Nodup)
    (hcnd : ∀ c ∈ p.children, c.extendsKeys.Nodup) :
    (effectiveExtends p pl).Nodup ∧
    (∀ c ∈ p.children, (effectiveChildExtends p c pl).Nodup) := by
  by_cases hbad : (p.hasTarget && p.target.isNone) = true
  · simp [placementValid, hbad] at hvalid
  simp only [placementValid, hbad, Bool.false_eq_true, ↓reduceIte] at hvalid
  rcases pl with ⟨hasOv, ovOpt⟩
  cases hasOv with
  | false =>
    constructor
    · unfold effectiveExtends Placement.effectiveOverride
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases ht : p.hasTransform = true
      · simp only [ht, ↓reduceIte]
        simp only [Bool.not_false, ↓reduceIte, ht] at hvalid
        cases hdt : p.target with
        | none => simp [hdt] at hvalid
        | some dt =>
          simp only [hdt, Bool.not_eq_true', decide_eq_false_iff_not] at hvalid
          simp only [Option.orElse_none]
          rw [List.nodup_append]
          refine ⟨hpnd, by simp, ?_⟩
          intro a ha b hb
          rw [List.mem_singleton] at hb
          subst hb
          exact fun eq => hvalid (eq ▸ ha)
      · simp only [ht, Bool.false_eq_true, ↓reduceIte]
        split
        · simp [remapExtKeys, hpnd]
        · exact hpnd
    · intro c hc
      unfold effectiveChildExtends Placement.effectiveOverride
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · simp [remapExtKeys, hcnd c hc]
      · exact hcnd c hc
  | true =>
    cases ovOpt with
    | none => simp at hvalid
    | some ov =>
      cases hdt : p.target with
      | none => simp [hdt] at hvalid
      | some dt =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hdt,
                   Bool.and_eq_true, List.all_eq_true] at hvalid
        obtain ⟨hpOk, hcOk⟩ := hvalid
        constructor
        · unfold effectiveExtends Placement.effectiveOverride
          simp only [↓reduceIte]
          by_cases ht : p.hasTransform = true
          · simp only [ht, ↓reduceIte, Option.orElse_some]
            simp only [ht, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at hpOk
            rw [List.nodup_append]
            refine ⟨hpnd, by simp, ?_⟩
            intro a ha b hb
            rw [List.mem_singleton] at hb
            subst hb
            exact fun eq => hpOk (eq ▸ ha)
          · simp only [ht, Bool.false_eq_true, ↓reduceIte, hdt, Option.isSome_some, remapExtKeys]
            simp only [ht, Bool.false_eq_true, ↓reduceIte] at hpOk
            split
            · rename_i hcond
              rw [if_pos (Bool.and_eq_true _ _ |>.mp hcond)] at hpOk
              simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hpOk
              exact nodup_map_replace hpnd hpOk
            · exact hpnd
        · intro c hc
          unfold effectiveChildExtends Placement.effectiveOverride
          simp only [↓reduceIte, hdt, Option.isSome_some, remapExtKeys]
          have hc' := hcOk c hc
          split
          · rename_i hcond
            rw [if_pos (Bool.and_eq_true _ _ |>.mp hcond)] at hc'
            simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc'
            exact nodup_map_replace (hcnd c hc) hc'
          · exact hcnd c hc

end EffectivePlacement

section CompilationAndProbe

variable {Handle Key : Type} [DecidableEq Key]

/-- Structural layer identifier matching `[handle t]` and `[handle :child idx t]` in `registry.clj`. -/
inductive LayerId (Handle Key : Type) where
  | parent (handle : Handle) (target : Key)
  | child (handle : Handle) (childIdx : Nat) (target : Key)
  deriving DecidableEq, Repr

/-- Compiled `:operate` stage metadata emitted by `compile-provide-and-operate-stages`. -/
structure CompiledOp (Handle Key : Type) where
  layerId : LayerId Handle Key
  target : Key
  rank : Rank
  deriving DecidableEq, Repr

/-- Compiled fiber representation (parent or declarative child). -/
structure CompiledFiber (Handle Key : Type) where
  requires : List Key
  provides : List Key
  ops : List (CompiledOp Handle Key)
  rank : Rank
  stageCount : Nat
  deriving DecidableEq, Repr

/-- Compiled `:install` child fiber (empty requirements, singleton provision, draw rank `idx`). -/
structure CompiledInstallChild (Key : Type) where
  name : Key
  drawRank : Nat
  deriving DecidableEq, Repr

/-- Full compiled output of `compile-plugin-fiber`. -/
structure CompiledPlugin (Handle Key : Type) where
  parent : CompiledFiber Handle Key
  installChildren : List (CompiledInstallChild Key)
  declChildren : List (CompiledFiber Handle Key × Nat)
  deriving DecidableEq, Repr

/-- Per-fiber summary node constructed by `descriptor-fiber-nodes` for `deferred-min-ranks`. -/
structure ProbeNode (Key : Type) where
  reqs : List Key
  provs : List Key
  targets : List Key
  rank : Rank
  deriving DecidableEq, Repr

private def zipIdx {α : Type} : List α → Nat → List (Nat × α)
  | [], _ => []
  | x :: xs, i => (i, x) :: zipIdx xs (i + 1)

private theorem zipIdx_length {α : Type} (xs : List α) (n : Nat) :
    (zipIdx xs n).length = xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons _ _ ih => simp [zipIdx, ih]

private theorem mem_zipIdx_ge {α : Type} {xs : List α} {n idx : Nat} {x : α}
    (h : (idx, x) ∈ zipIdx xs n) : n ≤ idx ∧ idx < n + xs.length := by
  induction xs generalizing n with
  | nil => cases h
  | cons y ys ih =>
    simp only [zipIdx, List.mem_cons] at h
    rcases h with h1 | h2
    · cases h1; simp only [List.length_cons]; omega
    · obtain ⟨hlo, hhi⟩ := ih h2
      simp only [List.length_cons]
      omega

private theorem zipIdx_pairwise_lt {α : Type} (xs : List α) (n : Nat) :
    (zipIdx xs n).Pairwise (fun a b => a.1 < b.1) := by
  induction xs generalizing n with
  | nil => exact .nil
  | cons y ys ih =>
    simp only [zipIdx, List.pairwise_cons]
    refine ⟨?_, ih (n + 1)⟩
    intro b hb
    obtain ⟨hlo, _⟩ := mem_zipIdx_ge hb
    omega

/-- Compile a plugin descriptor + placement + staged `:install` names into parent and
child fiber specs (`compile-plugin-fiber`). -/
def compilePlugin (handle : Handle) (order : Nat) (p : PluginSpec Key) (pl : Placement Key)
    (installed : List Key) : CompiledPlugin Handle Key :=
  let pExts := effectiveExtends p pl
  let pReqs := effectiveRequires p pl
  let pRank : Rank := (order, -1)
  let pOps := pExts.map (fun t => { layerId := .parent handle t, target := t, rank := pRank })
  let installKids := (zipIdx installed 0).map (fun (idx, k) => { name := k, drawRank := idx })
  let declKids := (zipIdx p.children 0).map (fun (idx, child) =>
    let cExts := effectiveChildExtends p child pl
    let cReqs := effectiveChildRequires p child pl
    let cRank : Rank := (order, Int.ofNat idx)
    let cOps := cExts.map (fun t => { layerId := .child handle idx t, target := t, rank := cRank })
    let cStageLen := max 1 (child.provides.length + cOps.length)
    ({ requires := cReqs, provides := child.provides, ops := cOps,
       rank := cRank, stageCount := cStageLen }, installed.length + idx))
  let pStageLen := max 1 (p.provides.length + pOps.length + installKids.length + declKids.length)
  { parent := { requires := pReqs, provides := p.provides, ops := pOps,
                rank := pRank, stageCount := pStageLen }
    installChildren := installKids
    declChildren := declKids }

/-- Build per-fiber probe nodes matching `descriptor-fiber-nodes`. -/
def descriptorFiberNodes (p : PluginSpec Key) (pl : Placement Key) (order : Nat)
    (extraProvs : List Key) : List (ProbeNode Key) :=
  let pExts := effectiveExtends p pl
  let pReqs := effectiveRequires p pl
  let parentNode : ProbeNode Key :=
    { reqs := pReqs, provs := p.provides ++ extraProvs, targets := pExts, rank := (order, -1) }
  let childNodes := (zipIdx p.children 0).map (fun (idx, child) =>
    { reqs := pReqs ++ effectiveChildRequires p child pl
      provs := child.provides
      targets := effectiveChildExtends p child pl
      rank := (order, Int.ofNat idx) })
  parentNode :: childNodes

/-- Compiler adequacy (parent): the compiled parent's requirements, operation targets,
rank, and total parent+`:install` provisions match the parent `ProbeNode` identically. -/
theorem compile_parent_matches_probe (handle : Handle) (order : Nat) (p : PluginSpec Key)
    (pl : Placement Key) (installed : List Key) :
    let cp := compilePlugin handle order p pl installed
    let nodes := descriptorFiberNodes p pl order installed
    ∃ pNode, nodes.head? = some pNode ∧
      cp.parent.requires = pNode.reqs ∧
      cp.parent.ops.map (·.target) = pNode.targets ∧
      cp.parent.rank = pNode.rank ∧
      cp.parent.provides ++ cp.installChildren.map (·.name) = pNode.provs := by
  refine ⟨(descriptorFiberNodes p pl order installed).head (by simp [descriptorFiberNodes]),
          by simp [descriptorFiberNodes], rfl, ?_, rfl, ?_⟩
  · simp [compilePlugin, descriptorFiberNodes, List.map_map, Function.comp_def]
  · simp only [compilePlugin, descriptorFiberNodes, List.map_map]
    congr 1
    have hmap : ∀ (xs : List Key) (n : Nat),
        ((zipIdx xs n).map (fun x => x.2)) = xs := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons y ys ih => intro n; simp [zipIdx, ih]
    exact hmap installed 0

/-- Compiler adequacy (children): every compiled declarative child matches its
corresponding `ProbeNode` on provisions, operation targets, rank, and effective
activation requirements (`parent.requires ++ child.requires`). -/
theorem compile_children_match_probe (handle : Handle) (order : Nat) (p : PluginSpec Key)
    (pl : Placement Key) (installed : List Key) :
    let cp := compilePlugin handle order p pl installed
    let childNodes := (descriptorFiberNodes p pl order installed).tail
    cp.declChildren.length = childNodes.length ∧
    cp.declChildren.map (fun (cf, _) =>
      { reqs := cp.parent.requires ++ cf.requires
        provs := cf.provides
        targets := cf.ops.map (·.target)
        rank := cf.rank : ProbeNode Key }) = childNodes := by
  simp only [compilePlugin, descriptorFiberNodes, List.tail_cons, List.length_map, List.map_map,
             true_and]
  apply List.map_congr_left
  intro entry _
  simp only [Function.comp_def, List.map_map]
  congr 1
  have hid : (fun (x : Key) => x) = id := rfl
  simp [hid]

/-- Every compiled `:operate` target in parent or child belongs to that fiber's own
`requires` list (discharging `cordis.core`'s `:operate` routing precondition). -/
theorem compile_ops_required (handle : Handle) (order : Nat) (p : PluginSpec Key)
    (pl : Placement Key) (installed : List Key) :
    let cp := compilePlugin handle order p pl installed
    (∀ op ∈ cp.parent.ops, op.target ∈ cp.parent.requires) ∧
    (∀ entry ∈ cp.declChildren, ∀ op ∈ entry.1.ops, op.target ∈ entry.1.requires) := by
  constructor
  · intro op hop
    simp only [compilePlugin, List.mem_map] at hop
    obtain ⟨t, ht, rfl⟩ := hop
    exact effectiveExtends_subset_requires p pl ht
  · intro entry hentry op hop
    simp only [compilePlugin, List.mem_map] at hentry
    obtain ⟨⟨idx, child⟩, _, rfl⟩ := hentry
    simp only [List.mem_map] at hop
    obtain ⟨t, ht, rfl⟩ := hop
    exact effectiveChildExtends_subset_requires p child pl ht

/-- All compiled ops across a single plugin have pairwise distinct `LayerId`s whenever
each fiber's effective extension targets are duplicate-free. -/
def allCompiledOps (cp : CompiledPlugin Handle Key) : List (CompiledOp Handle Key) :=
  cp.parent.ops ++ cp.declChildren.flatMap (fun entry => entry.1.ops)

/-- Every compiled op emitted for `(handle, order)` carries that handle and order in its
`LayerId` and `rank`, so ops from distinct handles (with distinct orders) automatically
have disjoint `LayerId`s and disjoint `Rank`s. -/
theorem compile_op_provenance (handle : Handle) (order : Nat) (p : PluginSpec Key)
    (pl : Placement Key) (installed : List Key)
    {op : CompiledOp Handle Key} (hop : op ∈ allCompiledOps (compilePlugin handle order p pl installed)) :
    op.rank.1 = order ∧
    ((op.layerId = .parent handle op.target ∧ op.rank = (order, -1)) ∨
     ∃ idx, op.layerId = .child handle idx op.target ∧ op.rank = (order, Int.ofNat idx)) := by
  unfold allCompiledOps at hop
  rcases List.mem_append.mp hop with hp | hc
  · simp only [compilePlugin, List.mem_map] at hp
    obtain ⟨t, _, rfl⟩ := hp
    exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · simp only [compilePlugin, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨entry, ⟨⟨idx, child⟩, _, rfl⟩, hop'⟩ := hc
    simp only [List.mem_map] at hop'
    obtain ⟨t, _, rfl⟩ := hop'
    exact ⟨rfl, .inr ⟨idx, rfl, rfl⟩⟩

/-- Distinct handles with distinct `:order` values produce completely disjoint `LayerId`s
and completely disjoint `Rank`s across all compiled ops (discharging `Slot.DistinctIds`
and `Slot.DistinctRanks`). -/
theorem compile_ops_disjoint_across_handles
    {h₁ h₂ : Handle} {o₁ o₂ : Nat} {p₁ p₂ : PluginSpec Key} {pl₁ pl₂ : Placement Key}
    {inst₁ inst₂ : List Key}
    (hHandle : h₁ ≠ h₂) (hOrder : o₁ ≠ o₂)
    {op₁ op₂ : CompiledOp Handle Key}
    (h1 : op₁ ∈ allCompiledOps (compilePlugin h₁ o₁ p₁ pl₁ inst₁))
    (h2 : op₂ ∈ allCompiledOps (compilePlugin h₂ o₂ p₂ pl₂ inst₂)) :
    op₁.layerId ≠ op₂.layerId ∧ op₁.rank ≠ op₂.rank := by
  obtain ⟨r1, id1⟩ := compile_op_provenance h₁ o₁ p₁ pl₁ inst₁ h1
  obtain ⟨r2, id2⟩ := compile_op_provenance h₂ o₂ p₂ pl₂ inst₂ h2
  refine ⟨?_, fun eq => hOrder (r1.symm.trans ((congrArg Prod.fst eq).trans r2))⟩
  intro eqId
  rcases id1 with ⟨e1, _⟩ | ⟨i1, e1, _⟩ <;> rcases id2 with ⟨e2, _⟩ | ⟨i2, e2, _⟩
  · rw [e1, e2] at eqId; exact hHandle (by injection eqId)
  · rw [e1, e2] at eqId; cases eqId
  · rw [e1, e2] at eqId; cases eqId
  · rw [e1, e2] at eqId; exact hHandle (by injection eqId)

/-- Preallocated child draw ranks across `:install` children followed by declarative
`:children` are strictly increasing (`0 .. total - 1`), hence finite and pairwise distinct. -/
theorem compile_child_drawRanks_strict (handle : Handle) (order : Nat) (p : PluginSpec Key)
    (pl : Placement Key) (installed : List Key) :
    let cp := compilePlugin handle order p pl installed
    let allRanks := cp.installChildren.map (·.drawRank) ++ cp.declChildren.map Prod.snd
    allRanks.length = installed.length + p.children.length ∧
    allRanks.Pairwise (· < ·) := by
  dsimp only [compilePlugin]
  simp only [List.length_append, List.length_map, zipIdx_length, true_and]
  have h1 : ((zipIdx installed 0).map (fun x => x.1)).Pairwise (· < ·) := by
    simpa [List.pairwise_map] using zipIdx_pairwise_lt installed 0
  have h2 : ((zipIdx p.children 0).map (fun x => installed.length + x.1)).Pairwise (· < ·) := by
    have hp := zipIdx_pairwise_lt p.children 0
    rw [List.pairwise_map]
    exact hp.imp (fun h => by omega)
  have hcross : ∀ a ∈ (zipIdx installed 0).map (fun x => x.1),
      ∀ b ∈ (zipIdx p.children 0).map (fun x => installed.length + x.1), a < b := by
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    obtain ⟨⟨ia, xa⟩, hia, rfl⟩ := ha
    obtain ⟨⟨ib, xb⟩, hib, rfl⟩ := hb
    obtain ⟨_, hhi⟩ := mem_zipIdx_ge hia
    omega
  simp only [List.map_map, Function.comp_def]
  exact List.pairwise_append.mpr ⟨h1, h2, hcross⟩

/-- Every compiled parent and declarative child fiber has a positive finite stage count. -/
theorem compile_stage_counts_pos (handle : Handle) (order : Nat) (p : PluginSpec Key)
    (pl : Placement Key) (installed : List Key) :
    let cp := compilePlugin handle order p pl installed
    0 < cp.parent.stageCount ∧ ∀ entry ∈ cp.declChildren, 0 < entry.1.stageCount := by
  constructor
  · simp only [compilePlugin]; omega
  · intro entry hentry
    simp only [compilePlugin, List.mem_map] at hentry
    obtain ⟨⟨_, _⟩, _, rfl⟩ := hentry
    dsimp only; omega

/-- Compiled stage action emitted by `compile-provide-and-operate-stages` and child
`:instantiate` compilation in `compile-plugin-fiber`. -/
inductive StageOp (Key : Type) where
  | provide (key : Key)
  | operate (target : Key)
  | instantiateInstall (name : Key)
  | instantiateDecl (childIdx : Nat)
  | unit
  deriving DecidableEq, Repr

/-- True iff a compiled stage op is a child `:instantiate` stage (which MUST spawn a
child fiber rather than taking a plain non-instantiating landing). -/
def StageOp.isInstantiate {Key : Type} : StageOp Key → Bool
  | .instantiateInstall _ => true
  | .instantiateDecl _ => true
  | _ => false

/-- Emit the linear stage sequence for a fiber (`compile-provide-and-operate-stages` +
optional child `:instantiate` stages, falling back to `[.unit]` when empty). -/
def compileFiberStages (provides targets : List Key) (extraInsts : List (StageOp Key) := []) :
    List (StageOp Key) :=
  let raw := provides.map .provide ++ targets.map .operate ++ extraInsts
  if raw.isEmpty then [.unit] else raw

/-- Insert a key into a list sorted by `lt`. -/
def insertByKey (lt : Key → Key → Bool) (x : Key) : List Key → List Key
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertByKey lt x ys

/-- Deterministic insertion sort over keys matching Clojure `(sort (keys ...))`. -/
def sortByKey (lt : Key → Key → Bool) : List Key → List Key
  | [] => []
  | x :: xs => insertByKey lt x (sortByKey lt xs)

omit [DecidableEq Key] in
theorem mem_insertByKey (lt : Key → Key → Bool) (x : Key) (xs : List Key) (k : Key) :
    k ∈ insertByKey lt x xs ↔ k = x ∨ k ∈ xs := by
  induction xs with
  | nil => simp [insertByKey]
  | cons y ys ih =>
    unfold insertByKey
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h') <;> simp [*]
      · rintro (rfl | rfl | h') <;> simp [*]

omit [DecidableEq Key] in
theorem mem_sortByKey (lt : Key → Key → Bool) (xs : List Key) (k : Key) :
    k ∈ sortByKey lt xs ↔ k ∈ xs := by
  induction xs with
  | nil => simp [sortByKey]
  | cons x xs ih => simp [sortByKey, mem_insertByKey, ih]

/-- Emit the exact compiled stage lists for parent, `:install` children, and declarative
`:children` sorted by `lt` (matching `(sort (keys provides-map))` and `(sort (keys exts))`
in `compile-provide-and-operate-stages`). -/
def compilePluginStagesSorted (lt : Key → Key → Bool) (p : PluginSpec Key) (pl : Placement Key)
    (installed : List Key) :
    List (StageOp Key) × List (List (StageOp Key)) × List (List (StageOp Key)) :=
  let pProvs := sortByKey lt p.provides
  let pExts := sortByKey lt (effectiveExtends p pl)
  let instOps := installed.map StageOp.instantiateInstall
  let declOps := (zipIdx p.children 0).map (fun (idx, _) => StageOp.instantiateDecl idx)
  let parentStages := compileFiberStages pProvs pExts (instOps ++ declOps)
  let installChildStages := installed.map (fun k => compileFiberStages [k] [])
  let declChildStages := p.children.map (fun c =>
    compileFiberStages (sortByKey lt c.provides) (sortByKey lt (effectiveChildExtends p c pl)))
  (parentStages, installChildStages, declChildStages)

/-- Compiled stage lists preserving input key order. -/
def compilePluginStages (p : PluginSpec Key) (pl : Placement Key) (installed : List Key) :
    List (StageOp Key) × List (List (StageOp Key)) × List (List (StageOp Key)) :=
  let pExts := effectiveExtends p pl
  let instOps := installed.map StageOp.instantiateInstall
  let declOps := (zipIdx p.children 0).map (fun (idx, _) => StageOp.instantiateDecl idx)
  let parentStages := compileFiberStages p.provides pExts (instOps ++ declOps)
  let installChildStages := installed.map (fun k => compileFiberStages [k] [])
  let declChildStages := p.children.map (fun c => compileFiberStages c.provides (effectiveChildExtends p c pl))
  (parentStages, installChildStages, declChildStages)

omit [DecidableEq Key] in
/-- Every compiled fiber stage list is non-empty (`stageCount ≥ 1`). -/
theorem compileFiberStages_ne_nil (provides targets : List Key)
    (extraInsts : List (StageOp Key) := []) :
    compileFiberStages provides targets extraInsts ≠ [] := by
  unfold compileFiberStages
  dsimp only
  cases h : provides.map StageOp.provide ++ targets.map StageOp.operate ++ extraInsts <;> simp

omit [DecidableEq Key] in
/-- Every declared provision `k ∈ provides` has a `.provide k` stage emitted by
`compileFiberStages`. -/
theorem provide_mem_compileFiberStages {provides targets : List Key}
    {extraInsts : List (StageOp Key)} {k : Key} (hk : k ∈ provides) :
    StageOp.provide k ∈ compileFiberStages provides targets extraInsts := by
  unfold compileFiberStages
  dsimp only
  have hmem : StageOp.provide k ∈
      provides.map StageOp.provide ++ targets.map StageOp.operate ++ extraInsts :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, hk, rfl⟩))
  cases h : provides.map StageOp.provide ++ targets.map StageOp.operate ++ extraInsts with
  | nil => rw [h] at hmem; cases hmem
  | cons x xs => rw [h] at hmem; simpa using hmem

/-- Table effect of executing one compiled stage on the acting fiber's own table
(`:provide k` binds `k`; other stages leave the acting fiber's own table unchanged). -/
def execStageTable {Val : Type} (tbl : Key → Option Val) (v : Val) :
    StageOp Key → (Key → Option Val)
  | .provide k => fun x => if x = k then some v else tbl x
  | _ => tbl

/-- Executing any compiled stage preserves every key already bound in `tbl`. -/
theorem execStageTable_preserves_bound {Val : Type} {tbl : Key → Option Val} {v : Val}
    {op : StageOp Key} {k : Key} (hb : (tbl k).isSome) :
    (execStageTable tbl v op k).isSome := by
  cases op with
  | provide k' =>
    unfold execStageTable
    by_cases h : k = k'
    · simp [h]
    · simp [h, hb]
  | operate _ => exact hb
  | instantiateInstall _ => exact hb
  | instantiateDecl _ => exact hb
  | unit => exact hb

/-- Executing `.provide k` binds `k` in the acting fiber's table. -/
theorem execStageTable_provide_binds {Val : Type} (tbl : Key → Option Val) (v : Val) (k : Key) :
    (execStageTable tbl v (.provide k) k).isSome := by
  simp [execStageTable]

/-- Execute a sequence of compiled stages onto an initial table. -/
def execStages {Val : Type} (tbl : Key → Option Val) (v : Val) :
    List (StageOp Key) → (Key → Option Val)
  | [] => tbl
  | op :: rest => execStages (execStageTable tbl v op) v rest

theorem execStages_preserves_bound {Val : Type} {tbl : Key → Option Val} {v : Val}
    {ops : List (StageOp Key)} {k : Key} (hb : (tbl k).isSome) :
    (execStages tbl v ops k).isSome := by
  induction ops generalizing tbl with
  | nil => exact hb
  | cons op rest ih => exact ih (execStageTable_preserves_bound hb)

/-- Executing any stage list containing `.provide k` binds `k` in the final table. -/
theorem execStages_binds_provide {Val : Type} {tbl : Key → Option Val} {v : Val}
    {ops : List (StageOp Key)} {k : Key} (hmem : StageOp.provide k ∈ ops) :
    (execStages tbl v ops k).isSome := by
  induction ops generalizing tbl with
  | nil => cases hmem
  | cons op rest ih =>
    simp only [execStages]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact execStages_preserves_bound (execStageTable_provide_binds tbl v k)
    · exact ih hrest

omit [DecidableEq Key] in
/-- Leaf fibers compiled with no child instantiations (`extraInsts = []`) emit zero
`:instantiate` stages. -/
theorem compileFiberStages_no_instantiate (provides targets : List Key) {st : StageOp Key}
    (hmem : st ∈ compileFiberStages provides targets []) : st.isInstantiate = false := by
  unfold compileFiberStages at hmem
  dsimp only at hmem
  split at hmem
  · simp only [List.mem_singleton] at hmem; subst hmem; rfl
  · simp only [List.append_nil, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

/-- Every `:instantiate` stage emitted by `compilePluginStagesSorted` corresponds either to
an `:install` name in `installed` or an in-bounds declarative child index `< p.children.length`. -/
theorem compilePluginStagesSorted_inst_bounds (lt : Key → Key → Bool) (p : PluginSpec Key)
    (pl : Placement Key) (installed : List Key) {st : StageOp Key}
    (hmem : st ∈ (compilePluginStagesSorted lt p pl installed).1)
    (hinst : st.isInstantiate = true) :
    (∃ k ∈ installed, st = .instantiateInstall k) ∨
    (∃ idx, idx < p.children.length ∧ st = .instantiateDecl idx) := by
  unfold compilePluginStagesSorted compileFiberStages at hmem
  dsimp only at hmem
  split at hmem
  · simp only [List.mem_singleton] at hmem; subst hmem; cases hinst
  · simp only [List.mem_append, List.mem_map] at hmem
    rcases hmem with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | (⟨k, hk, rfl⟩ | ⟨⟨idx, c⟩, hzip, rfl⟩))
    · cases hinst
    · cases hinst
    · exact .inl ⟨k, hk, rfl⟩
    · exact .inr ⟨idx, by have h := mem_zipIdx_ge hzip; omega, rfl⟩

/-- Compiled `TotalProvision`: executing the compiled stage chain of a fiber binds EVERY
declared provision `k ∈ provides` by the time execution finishes. -/
theorem compileFiberStages_total_provision {Val : Type} (tbl : Key → Option Val) (v : Val)
    (provides targets : List Key) (extraInsts : List (StageOp Key) := []) :
    ∀ k ∈ provides, (execStages tbl v (compileFiberStages provides targets extraInsts) k).isSome :=
  fun _ hk => execStages_binds_provide (provide_mem_compileFiberStages hk)

end CompilationAndProbe

end CordisHost.Compiler
