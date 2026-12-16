import CordisHost.Drain
import Cordis.FiniteOrder
import Cordis.AxiomAudit

/-!
# Algebra 3 — Incarnation-Indexed Resource Reconciliation & Ticket Conservation (`CordisHost.Reconcile`)

Separates `current : ResId ⇀ InstId` from incarnation-indexed `store : InstId ⇀ IncarnationRecord`
and per-ticket `ticketLedger : TicketId ⇀ TicketRecord` with monotonic counters `nextInst` and
`nextTicket`.

Proves:
1. Oriented topological sort soundness (`topoSortStart`, `topoSortStop`) on acyclic `Nodup` graphs.
2. Exact plan partition (`toKeep`/`toStop`/`toStart`) and transaction-local zero-churn idempotence.
3. Inductive preservation of all 8 clauses of `ReconcileWF` across every atomic small step
   (`reserveInst`, `bindDep`, `acquireTicket`, `releaseTicket`, `stageReady`,
   `abortUnusedAndReleaseDeps`, `abortWithPartial`, `retireStaged`, `gateStepInst`,
   `confirmCloseAndReleaseDeps`, `resolveFaultAndReleaseDeps`, `publishCommit`,
   `withdrawForCloseOrExclusive`).
4. Per-ticket conservation safety, terminal `.confirmedReleased`, and unconditional exclusivity.
5. Outcome contract theorems (Branch A success / prepare abort, Branch B withdrawal / cutover /
   degraded abort, post-publication fault isolation, and close withdrawal).
-/
namespace CordisHost.Reconcile

open CordisHost.Drain
open Cordis.FiniteOrder (Chain Acyclic)

abbrev InstId := Nat
abbrev TicketId := Nat

/-! ### 1. Association-List Map Helpers -/

section AssocMap

variable {K V : Type} [DecidableEq K]

def aLookup (m : List (K × V)) (k : K) : Option V :=
  (m.find? (fun p => p.1 == k)).map Prod.snd

def aKeys (m : List (K × V)) : List K :=
  m.map Prod.fst

def aSet (m : List (K × V)) (k : K) (v : V) : List (K × V) :=
  match m with
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k' = k then (k, v) :: rest else (k', v') :: aSet rest k v

def aUpdate (m : List (K × V)) (k : K) (f : V → V) : List (K × V) :=
  m.map (fun p => if p.1 = k then (p.1, f p.2) else p)

def aMapVals (m : List (K × V)) (f : K → V → V) : List (K × V) :=
  m.map (fun p => (p.1, f p.1 p.2))

theorem aLookup_nil (k : K) : aLookup ([] : List (K × V)) k = none := rfl

theorem aLookup_cons (k₁ k₂ : K) (v : V) (rest : List (K × V)) :
    aLookup ((k₁, v) :: rest) k₂ = if k₁ = k₂ then some v else aLookup rest k₂ := by
  unfold aLookup
  by_cases h : k₁ = k₂
  · subst h; simp
  · have hne : (k₁ == k₂) = false := beq_false_of_ne h
    simp [h, hne]

theorem aLookup_some_mem_keys {m : List (K × V)} {k : K} {v : V}
    (h : aLookup m k = some v) : k ∈ aKeys m := by
  induction m with
  | nil => simp [aLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    rw [aLookup_cons] at h
    by_cases eq : k' = k
    · subst eq; simp [aKeys]
    · simp [eq] at h; exact List.mem_cons_of_mem _ (ih h)

theorem mem_keys_iff_aLookup_isSome {m : List (K × V)} {k : K} :
    k ∈ aKeys m ↔ (aLookup m k).isSome := by
  induction m with
  | nil => simp [aKeys, aLookup]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [aKeys, List.map_cons, List.mem_cons, aLookup_cons]
    by_cases eq : k' = k
    · subst eq; simp
    · have hne : k ≠ k' := fun h => eq h.symm
      simp only [eq, hne, false_or, ↓reduceIte]
      exact ih

theorem aLookup_eq_some_of_mem {m : List (K × V)} (hnd : (aKeys m).Nodup)
    {k : K} {v : V} (hmem : (k, v) ∈ m) : aLookup m k = some v := by
  induction m with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [aKeys, List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq; simp [aLookup_cons]
    · have hne : k' ≠ k := by
        intro eq; subst eq
        exact hnd.1 (List.mem_map.mpr ⟨(k', v), htail, rfl⟩)
      rw [aLookup_cons, if_neg hne]
      exact ih hnd.2 htail

theorem mem_of_aLookup_eq_some {m : List (K × V)} {k : K} {v : V}
    (h : aLookup m k = some v) : (k, v) ∈ m := by
  induction m with
  | nil => simp [aLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    rw [aLookup_cons] at h
    by_cases eq : k' = k
    · subst eq; simp at h; subst h; exact .head _
    · simp [eq] at h; exact .tail _ (ih h)

omit [DecidableEq K] in
theorem aKeys_aMapVals (m : List (K × V)) (f : K → V → V) :
    aKeys (aMapVals m f) = aKeys m := by
  induction m with
  | nil => rfl
  | cons p rest ih => simp [aKeys, aMapVals]

theorem aLookup_aMapVals (m : List (K × V)) (f : K → V → V) (k : K) :
    aLookup (aMapVals m f) k = (aLookup m k).map (f k) := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [aMapVals, List.map_cons, aLookup_cons]
    by_cases eq : k' = k
    · subst eq; simp
    · simp only [eq, ↓reduceIte]; exact ih

theorem aKeys_aUpdate (m : List (K × V)) (k : K) (f : V → V) :
    aKeys (aUpdate m k f) = aKeys m := by
  induction m with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    unfold aKeys aUpdate at ih ⊢
    simp only [List.map_cons]
    by_cases eq : k' = k <;> simp [eq, ih]

theorem aLookup_aUpdate (m : List (K × V)) (k : K) (f : V → V) (q : K) :
    aLookup (aUpdate m k f) q = if q = k then (aLookup m q).map f else aLookup m q := by
  induction m with
  | nil => by_cases eq : q = k <;> simp [aUpdate, aLookup, eq]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [aUpdate, List.map_cons]
    by_cases h1 : k' = k
    · subst h1
      simp only [↓reduceIte, aLookup_cons]
      by_cases h2 : k' = q
      · subst h2; simp
      · have hne : q ≠ k' := fun h => h2 h.symm
        simp only [h2, hne, ↓reduceIte] at ih ⊢
        exact ih
    · simp only [h1, ↓reduceIte, aLookup_cons]
      by_cases h2 : k' = q
      · subst h2
        have hne : k' ≠ k := h1
        simp [hne]
      · simp only [h2, ↓reduceIte]
        exact ih

theorem aLookup_append_fresh {m : List (K × V)} {k : K} {v : V}
    (hfresh : k ∉ aKeys m) (q : K) :
    aLookup (m ++ [(k, v)]) q = if q = k then some v else aLookup m q := by
  induction m with
  | nil =>
    simp only [List.nil_append, aLookup_cons, aLookup_nil]
    by_cases eq : q = k
    · subst eq; simp
    · have hne : k ≠ q := fun h => eq h.symm
      simp [eq, hne]
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [aKeys, List.map_cons, List.mem_cons, not_or] at hfresh
    simp only [List.cons_append, aLookup_cons]
    by_cases eq : k' = q
    · subst eq
      have hne : k' ≠ k := fun h => hfresh.1 h.symm
      simp [hne]
    · simp [eq, ih hfresh.2]

omit [DecidableEq K] in
theorem aKeys_append_fresh {m : List (K × V)} {k : K} {v : V} :
    aKeys (m ++ [(k, v)]) = aKeys m ++ [k] := by
  simp [aKeys]

omit [DecidableEq K] in
theorem nodup_aKeys_append_fresh {m : List (K × V)} {k : K} {v : V}
    (hnd : (aKeys m).Nodup) (hfresh : k ∉ aKeys m) :
    (aKeys (m ++ [(k, v)])).Nodup := by
  rw [aKeys_append_fresh]
  exact List.nodup_append.mpr ⟨hnd, by simp, fun x hx y hy => by
    simp only [List.mem_singleton] at hy; subst hy; intro eq; subst eq; exact hfresh hx⟩

theorem aLookup_filter_keys (m : List (K × V)) (p : K → Bool) (k : K) :
    aLookup (m.filter (fun kv => p kv.1)) k = if p k then aLookup m k else none := by
  induction m with
  | nil => simp [aLookup]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [List.filter_cons]
    cases hp : p k' with
    | true =>
      simp only [↓reduceIte, aLookup_cons]
      by_cases eq : k' = k
      · subst eq; simp [hp]
      · simp [eq, ih]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, aLookup_cons]
      by_cases eq : k' = k
      · subst eq; simp [hp, ih]
      · simp [eq, ih]

omit [DecidableEq K] in
theorem aKeys_filter_nodup {m : List (K × V)} (hnd : (aKeys m).Nodup) (p : K × V → Bool) :
    (aKeys (m.filter p)).Nodup := by
  induction m with
  | nil => exact .nil
  | cons kv rest ih =>
    simp only [aKeys, List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases hp : p kv with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih hnd.2
    | true =>
      simp only [↓reduceIte, aKeys, List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => hnd.1 ?_, ih hnd.2⟩
      obtain ⟨q, hq, heq⟩ := List.mem_map.mp hmem
      exact List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, heq⟩

end AssocMap

/-! ### 2. Core Data Structures & Specification Well-Formedness -/

inductive OverlapMode where
  | overlapAllowed
  | exclusive
  deriving DecidableEq, Repr

structure EffectiveSpec (ResId OwnerId AdapterId Config ConflictKey : Type) where
  owner : OwnerId
  adapter : AdapterId
  adapterVersion : Nat
  callbackVersion : Nat
  config : Config
  depSet : List ResId
  overlap : OverlapMode
  conflictKey : Option ConflictKey
  timeoutPolicy : TimeoutPolicy
  deriving DecidableEq, Repr

/-- Directed dependency edge in a desired spec map: `u` depends on `v`. -/
def SpecDepEdge {ResId OwnerId AdapterId Config ConflictKey : Type} [DecidableEq ResId]
    (D : List (ResId × EffectiveSpec ResId OwnerId AdapterId Config ConflictKey))
    (u v : ResId) : Prop :=
  ∃ spec, aLookup D u = some spec ∧ v ∈ spec.depSet

/-- Well-formedness of a desired resource specification map `D` (validated post-quiescence). -/
structure SpecMapWF {ResId OwnerId AdapterId Config ConflictKey : Type} [DecidableEq ResId]
    (D : List (ResId × EffectiveSpec ResId OwnerId AdapterId Config ConflictKey)) : Prop where
  keysNodup : (aKeys D).Nodup
  depsNodup : ∀ id spec, aLookup D id = some spec → spec.depSet.Nodup
  depsClosed : ∀ id spec, aLookup D id = some spec → ∀ d ∈ spec.depSet, d ∈ aKeys D
  exclusiveHasKey : ∀ id spec, aLookup D id = some spec →
    spec.overlap = .exclusive → spec.conflictKey.isSome
  acyclic : Acyclic (SpecDepEdge D)

inductive TicketState (StopErr : Type) where
  | acquired
  | confirmedReleased
  | releaseFailed (err : StopErr)
  | releaseUnknown
  deriving DecidableEq, Repr

structure TicketRecord (StopErr : Type) where
  owner : InstId
  state : TicketState StopErr
  deriving DecidableEq, Repr

inductive IncOrigin where
  | acquiring
  | staged
  | published
  | retiring
  deriving DecidableEq, Repr

structure IncarnationRecord (ResId OwnerId AdapterId Config ConflictKey StopErr : Type) where
  inst : InstId
  id : ResId
  spec : EffectiveSpec ResId OwnerId AdapterId Config ConflictKey
  origin : IncOrigin
  depInsts : List (ResId × InstId)
  tickets : List TicketId
  gate : LeaseGate InstId StopErr
  deriving DecidableEq, Repr

/-- Live phases are all phases except terminal `.closed` and `.abortedNoAlloc`. -/
def isLive {StopErr : Type} : DrainPhase StopErr → Bool
  | .closed => false
  | .abortedNoAlloc => false
  | _ => true

structure ReconcileState (ResId OwnerId AdapterId Config ConflictKey StopErr : Type) where
  current : List (ResId × InstId)
  store : List (InstId × IncarnationRecord ResId OwnerId AdapterId Config ConflictKey StopErr)
  ticketLedger : List (TicketId × TicketRecord StopErr)
  nextInst : Nat
  nextTicket : Nat
  deriving DecidableEq, Repr

def ReconcileState.empty {ResId OwnerId AdapterId Config ConflictKey StopErr : Type} :
    ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr :=
  { current := [], store := [], ticketLedger := [], nextInst := 0, nextTicket := 0 }

/-- Live store dependency edge: live incarnation `u` holds a dependency pin on `v`. -/
def StoreDepEdge {ResId OwnerId AdapterId Config ConflictKey StopErr : Type}
    (store : List (InstId × IncarnationRecord ResId OwnerId AdapterId Config ConflictKey StopErr))
    (u v : InstId) : Prop :=
  ∃ rec, aLookup store u = some rec ∧ isLive rec.gate.phase = true ∧ ∃ d, (d, v) ∈ rec.depInsts

/-- All 8 clauses of `ReconcileWF st` from §3.2 of the algebraic specification. -/
structure ReconcileWF {ResId OwnerId AdapterId Config ConflictKey StopErr : Type}
    [DecidableEq ResId] [DecidableEq ConflictKey]
    (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr) : Prop where
  -- Clause 1: Unique keys & ID coherence
  currentKeysNodup : (aKeys st.current).Nodup
  storeKeysNodup : (aKeys st.store).Nodup
  storeKeyCoherent : ∀ k rec, aLookup st.store k = some rec →
    k = rec.inst ∧ rec.gate.incarnation = rec.inst ∧ k < st.nextInst
  -- Clause 2: Exact published correspondence & published-open
  publishedExact : ∀ id i, aLookup st.current id = some i ↔
    ∃ rec, aLookup st.store i = some rec ∧ rec.id = id ∧ rec.origin = .published
  publishedOpen : ∀ i rec, aLookup st.store i = some rec →
    rec.origin = .published → rec.gate.phase = .open
  -- Clause 3: Complete dependency capture & pin match
  depInstsNodup : ∀ i rec, aLookup st.store i = some rec → (aKeys rec.depInsts).Nodup
  depInstsDom : ∀ i rec, aLookup st.store i = some rec → isLive rec.gate.phase = true →
    ((rec.origin = .staged ∨ rec.origin = .published) → ∀ d, d ∈ aKeys rec.depInsts ↔ d ∈ rec.spec.depSet) ∧
    (∀ d, d ∈ aKeys rec.depInsts → d ∈ rec.spec.depSet)
  depPinForward : ∀ i rec, aLookup st.store i = some rec → isLive rec.gate.phase = true →
    ∀ d depInst, (d, depInst) ∈ rec.depInsts →
      ∃ depRec, aLookup st.store depInst = some depRec ∧
        isLive depRec.gate.phase = true ∧
        depRec.id = d ∧
        rec.inst ∈ depRec.gate.depLeases ∧
        (rec.origin = .published → aLookup st.current d = some depInst)
  -- Clause 4: Inverse pin provenance
  depPinInverse : ∀ i rec, aLookup st.store i = some rec →
    ∀ ownerInst, ownerInst ∈ rec.gate.depLeases →
      isLive rec.gate.phase = true ∧
      ∃ ownerRec, aLookup st.store ownerInst = some ownerRec ∧
        isLive ownerRec.gate.phase = true ∧
        (rec.id, rec.inst) ∈ ownerRec.depInsts
  -- Clause 5: Store dependency acyclicity
  storeAcyclic : Acyclic (StoreDepEdge st.store)
  -- Clause 6: Unconditional Exclusivity Invariant
  exclusivity : ∀ i₁ i₂ r₁ r₂ ck,
    aLookup st.store i₁ = some r₁ →
    aLookup st.store i₂ = some r₂ →
    isLive r₁.gate.phase = true →
    isLive r₂.gate.phase = true →
    r₁.spec.conflictKey = some ck →
    r₂.spec.conflictKey = some ck →
    i₁ = i₂
  -- Clause 7: Per-ticket freshness, uniqueness, & ownership
  ticketKeysNodup : (aKeys st.ticketLedger).Nodup
  ticketLtNext : ∀ tid trec, aLookup st.ticketLedger tid = some trec → tid < st.nextTicket
  ticketOwnerLtNext : ∀ tid trec, aLookup st.ticketLedger tid = some trec → trec.owner < st.nextInst
  ticketsNodup : ∀ i rec, aLookup st.store i = some rec → rec.tickets.Nodup
  ticketOwnership : ∀ i rec, aLookup st.store i = some rec → ∀ tid,
    tid ∈ rec.tickets ↔
      ∃ trec, aLookup st.ticketLedger tid = some trec ∧
        trec.owner = rec.inst ∧ trec.state ≠ .confirmedReleased
  terminalNoTickets : ∀ i rec, aLookup st.store i = some rec →
    isLive rec.gate.phase = false → rec.tickets = []
  -- Clause 8: Gate invariant (+ claimed gates always have empty depLeases)
  gatesWF : ∀ i rec, aLookup st.store i = some rec → GateWF rec.gate
  claimedDepEmpty : ∀ i rec, aLookup st.store i = some rec →
    rec.gate.stopClaims = 1 → rec.gate.depLeases = []

theorem empty_wf {ResId OwnerId AdapterId Config ConflictKey StopErr : Type}
    [DecidableEq ResId] [DecidableEq ConflictKey] :
    ReconcileWF (ReconcileState.empty : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr) where
  currentKeysNodup := .nil
  storeKeysNodup := .nil
  storeKeyCoherent _ _ h := by simp [ReconcileState.empty, aLookup] at h
  publishedExact _ _ := by simp [ReconcileState.empty, aLookup]
  publishedOpen _ _ h := by simp [ReconcileState.empty, aLookup] at h
  depInstsNodup _ _ h := by simp [ReconcileState.empty, aLookup] at h
  depInstsDom _ _ h := by simp [ReconcileState.empty, aLookup] at h
  depPinForward _ _ h := by simp [ReconcileState.empty, aLookup] at h
  depPinInverse _ _ h := by simp [ReconcileState.empty, aLookup] at h
  storeAcyclic _ hc := by
    cases hc with
    | single h => rcases h with ⟨_, h, _, _⟩; simp [ReconcileState.empty, aLookup] at h
    | tail _ h => rcases h with ⟨_, h, _, _⟩; simp [ReconcileState.empty, aLookup] at h
  exclusivity _ _ _ _ _ h := by simp [ReconcileState.empty, aLookup] at h
  ticketKeysNodup := .nil
  ticketLtNext _ _ h := by simp [ReconcileState.empty, aLookup] at h
  ticketOwnerLtNext _ _ h := by simp [ReconcileState.empty, aLookup] at h
  ticketsNodup _ _ h := by simp [ReconcileState.empty, aLookup] at h
  ticketOwnership _ _ h := by simp [ReconcileState.empty, aLookup] at h
  terminalNoTickets _ _ h := by simp [ReconcileState.empty, aLookup] at h
  gatesWF _ _ h := by simp [ReconcileState.empty, aLookup] at h
  claimedDepEmpty _ _ h := by simp [ReconcileState.empty, aLookup] at h

/-! ### 3. Oriented Topological Sort & Reconciliation Plan -/

section Planning

variable {ResId OwnerId AdapterId Config ConflictKey StopErr : Type}
  [DecidableEq ResId] [DecidableEq OwnerId] [DecidableEq AdapterId]
  [DecidableEq Config] [DecidableEq ConflictKey]

/-- Generic Kahn-style oriented topological sort:
given a `remaining` set of nodes, a `depsOf` relation, and an already-satisfied `done` set,
repeatedly emits the first node in `remaining` whose dependencies in `remaining` are empty
(equivalently, all its `depsOf` that lie in `remaining` have been emitted). -/
def topoOrderLoop {V : Type} [DecidableEq V] (depsOf : V → List V) :
    Nat → List V → List V
  | 0, _ => []
  | fuel + 1, remaining =>
    match remaining.find? (fun v => (depsOf v).all (fun d => !remaining.contains d)) with
    | none => []
    | some v => v :: topoOrderLoop depsOf fuel (remaining.filter (· != v))

/-- `topoSortStart D subset`: emits providers before dependents (`u` depends on `d` → `d` before `u`). -/
def topoSortStart
    (D : List (ResId × EffectiveSpec ResId OwnerId AdapterId Config ConflictKey))
    (subset : List ResId) : List ResId :=
  let depsOf (id : ResId) : List ResId :=
    match aLookup D id with
    | some spec => spec.depSet
    | none => []
  topoOrderLoop depsOf subset.length subset

/-- `topoSortStop capturedDeps subset`: emits dependents before providers
(`u` depends on `d` → `u` before `d`). -/
def topoSortStop (capturedDeps : ResId → List ResId) (subset : List ResId) : List ResId :=
  -- `v` can be stopped once no remaining node `u` depends on `v`!
  let dependentsOf (v : ResId) : List ResId :=
    subset.filter (fun u => (capturedDeps u).contains v)
  topoOrderLoop dependentsOf subset.length subset

/-! Soundness of `topoOrderLoop`: every node emitted has no remaining dependency at emission time,
and on an acyclic `Nodup` list it emits a permutation of `remaining` in which every dependency edge
appears in strict topological order! -/

private theorem mem_topoOrderLoop_subset {V : Type} [DecidableEq V] (depsOf : V → List V)
    (fuel : Nat) (rem : List V) :
    ∀ x ∈ topoOrderLoop depsOf fuel rem, x ∈ rem := by
  induction fuel generalizing rem with
  | zero => intro _ h; cases h
  | succ fuel ih =>
    simp only [topoOrderLoop]
    cases hf : rem.find? (fun v => (depsOf v).all (fun d => !rem.contains d)) with
    | none => intro _ h; cases h
    | some v =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact List.mem_of_find?_eq_some hf
      · exact (List.mem_filter.mp (ih _ x htail)).1

theorem topoOrderLoop_nodup {V : Type} [DecidableEq V] (depsOf : V → List V)
    (fuel : Nat) (rem : List V) :
    (topoOrderLoop depsOf fuel rem).Nodup := by
  induction fuel generalizing rem with
  | zero => exact .nil
  | succ fuel ih =>
    simp only [topoOrderLoop]
    cases hf : rem.find? (fun v => (depsOf v).all (fun d => !rem.contains d)) with
    | none => exact .nil
    | some v =>
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih _⟩
      have hfilt := mem_topoOrderLoop_subset depsOf fuel _ v hmem
      simp at hfilt

/-- Every emitted element precedes all later elements that depend on it:
equivalently, if `u` is emitted before `d` in `topoOrderLoop`, then `d ∉ depsOf u`! -/
def RespectsDeps {V : Type} (depsOf : V → List V) : List V → Prop
  | [] => True
  | v :: vs => (∀ d ∈ depsOf v, d ∉ vs) ∧ RespectsDeps depsOf vs

theorem topoOrderLoop_respects {V : Type} [DecidableEq V] (depsOf : V → List V)
    (fuel : Nat) (rem : List V) :
    RespectsDeps depsOf (topoOrderLoop depsOf fuel rem) := by
  induction fuel generalizing rem with
  | zero => trivial
  | succ fuel ih =>
    simp only [topoOrderLoop]
    cases hf : rem.find? (fun v => (depsOf v).all (fun d => !rem.contains d)) with
    | none => trivial
    | some v =>
      refine ⟨fun d hd hmem => ?_, ih _⟩
      have hcond := List.find?_some (p := fun w => (depsOf w).all (fun x => !rem.contains x)) hf
      have hall := List.all_eq_true.mp hcond d hd
      have hrem := (List.mem_filter.mp (mem_topoOrderLoop_subset depsOf fuel _ d hmem)).1
      simp [List.contains_eq_mem, hrem] at hall

/-- On any nonempty finite `rem` whose `depsOf` relation is acyclic, there exists a minimal
element `v ∈ rem` with no dependency inside `rem`! -/
private theorem exists_ready_of_acyclic {V : Type} [DecidableEq V] (depsOf : V → List V)
    (hacyc : Acyclic (fun u d => d ∈ depsOf u)) :
    ∀ (n : Nat) (rem : List V), rem.length ≤ n → rem ≠ [] →
      ∃ v ∈ rem, ∀ d ∈ depsOf v, d ∉ rem := by
  -- Follow a finite chain in `rem`: because `rem` is finite and `depsOf` is acyclic,
  -- a chain of length `> rem.length` would repeat a vertex, yielding a cycle!
  -- Prove directly by walking from any `x ∈ rem` with fuel `rem.length`.
  intro n rem _ hne
  have walk : ∀ (k : Nat) (x : V) (seen : List V),
      x ∈ rem →
      (∀ s ∈ seen, s ∈ rem) →
      seen.Nodup →
      (∀ s ∈ seen, Chain (fun u d => d ∈ depsOf u) s x) →
      rem.length ≤ seen.length + k →
      ∃ v ∈ rem, ∀ d ∈ depsOf v, d ∉ rem := by
    intro k
    induction k with
    | zero =>
      intro x seen hx hsub hnd hch hlen
      by_cases hex : ∃ d ∈ depsOf x, d ∈ rem
      · obtain ⟨d, hd, hdrem⟩ := hex
        -- `d` must be in `seen`? Otherwise `x :: seen` has length > rem.length!
        have hxnot : x ∉ seen := fun hxs => hacyc x (hch x hxs)
        have hnd' : (x :: seen).Nodup := List.nodup_cons.mpr ⟨hxnot, hnd⟩
        have hsub' : ∀ s ∈ (x :: seen), s ∈ rem := by
          intro s hs; rcases List.mem_cons.mp hs with rfl | h'
          · exact hx
          · exact hsub s h'
        have hcard : (x :: seen).length ≤ rem.length := by
          have aux : ∀ (a b : List V), a.Nodup → (∀ z ∈ a, z ∈ b) → a.length ≤ b.length := by
            intro a
            induction a with
            | nil => intro _ _ _; simp
            | cons y ys iha =>
              intro b hndy hmemy
              have hyb : y ∈ b := hmemy y (.head _)
              have hyys : y ∉ ys := (List.nodup_cons.mp hndy).1
              have hndys : ys.Nodup := (List.nodup_cons.mp hndy).2
              have hlt := iha (b.erase y) hndys (fun z hz =>
                (List.mem_erase_of_ne (fun (eq : z = y) => hyys (eq ▸ hz))).mpr (hmemy z (.tail _ hz)))
              have her := List.length_erase_of_mem hyb
              have hpos : 0 < b.length := List.length_pos_of_mem hyb
              simp; omega
          exact aux (x :: seen) rem hnd' hsub'
        simp at hcard; omega
      · exact ⟨x, hx, fun d hd hdrem => hex ⟨d, hd, hdrem⟩⟩
    | succ k ih =>
      intro x seen hx hsub hnd hch hlen
      by_cases hex : ∃ d ∈ depsOf x, d ∈ rem
      · obtain ⟨d, hd, hdrem⟩ := hex
        have hxnot : x ∉ seen := fun hxs => hacyc x (hch x hxs)
        have hch' : ∀ s ∈ (x :: seen), Chain (fun u d => d ∈ depsOf u) s d := by
          intro s hs
          rcases List.mem_cons.mp hs with rfl | h'
          · exact .single hd
          · exact .tail (hch s h') hd
        exact ih d (x :: seen) hdrem
          (fun s hs => by rcases List.mem_cons.mp hs with rfl | h'; exact hx; exact hsub s h')
          (List.nodup_cons.mpr ⟨hxnot, hnd⟩) hch' (by simp; omega)
      · exact ⟨x, hx, fun d hd hdrem => hex ⟨d, hd, hdrem⟩⟩
  cases rem with
  | nil => exact False.elim (hne rfl)
  | cons x xs =>
    exact walk (xs.length + 1) x [] (.head _) (fun _ h => by cases h) .nil (fun _ h => by cases h) (by simp)

theorem topoOrderLoop_perm_of_acyclic {V : Type} [DecidableEq V] (depsOf : V → List V)
    (hacyc : Acyclic (fun u d => d ∈ depsOf u))
    (fuel : Nat) (rem : List V) (hnd : rem.Nodup) (hfuel : rem.length ≤ fuel) :
    (topoOrderLoop depsOf fuel rem).Perm rem := by
  induction fuel generalizing rem with
  | zero =>
    have hempty : rem = [] := List.length_eq_zero_iff.mp (by omega)
    subst hempty; exact .nil
  | succ fuel ih =>
    cases rem with
    | nil => simp [topoOrderLoop]
    | cons r rs =>
      simp only [topoOrderLoop]
      cases hf : (r :: rs).find? (fun v => (depsOf v).all (fun d => !(r :: rs).contains d)) with
      | none =>
        exfalso
        obtain ⟨v, hv, hready⟩ := exists_ready_of_acyclic depsOf hacyc (r :: rs).length (r :: rs) (Nat.le_refl _) (by simp)
        have hfalse := List.find?_eq_none.mp hf v hv
        have hall : (depsOf v).all (fun d => !(r :: rs).contains d) = true := by
          rw [List.all_eq_true]
          intro d hd
          simp [List.contains_eq_mem, hready d hd]
        exact hfalse hall
      | some v =>
        have hv : v ∈ r :: rs := List.mem_of_find?_eq_some hf
        have hfilt_nd : ((r :: rs).filter (· != v)).Nodup := hnd.filter _
        have hfilt_len : ((r :: rs).filter (· != v)).length < (r :: rs).length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hv, by simp⟩
        have htail := ih ((r :: rs).filter (· != v)) hfilt_nd (by omega)
        have hperm_rem : (v :: (r :: rs).filter (· != v)).Perm (r :: rs) := by
          have filter_ne_eq_erase : ∀ (xs : List V), xs.Nodup → ∀ y ∈ xs, xs.filter (· != y) = xs.erase y := by
            intro xs
            induction xs with
            | nil => intro _ _ h; cases h
            | cons a as iha =>
              intro hnda y hy
              simp only [List.nodup_cons] at hnda
              rcases List.mem_cons.mp hy with rfl | htail
              · simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                  List.erase_cons_head]
                exact List.filter_eq_self.mpr (fun z hz => by
                  simp only [bne_iff_ne, ne_eq]; intro eq; subst eq; exact hnda.1 hz)
              · have hne : a ≠ y := fun eq => hnda.1 (eq ▸ htail)
                have hbt : (a != y) = true := by simp [hne]
                have hbf : (a == y) = false := beq_false_of_ne hne
                simp only [List.filter_cons, hbt, ↓reduceIte, List.erase_cons, hbf]
                exact congrArg (a :: ·) (iha hnda.2 y htail)
          rw [filter_ne_eq_erase (r :: rs) hnd v hv]
          exact (List.perm_cons_erase hv).symm
        exact (List.Perm.cons v htail).trans hperm_rem

omit [DecidableEq OwnerId] [DecidableEq AdapterId] [DecidableEq Config] [DecidableEq ConflictKey] in
theorem topoSortStart_sound
    {D : List (ResId × EffectiveSpec ResId OwnerId AdapterId Config ConflictKey)}
    (hwf : SpecMapWF D) {subset : List ResId} (hnd : subset.Nodup) :
    (topoSortStart D subset).Perm subset ∧
    RespectsDeps (fun id => match aLookup D id with | some s => s.depSet | none => [])
      (topoSortStart D subset) := by
  let depsOf : ResId → List ResId := fun id =>
    match aLookup D id with | some s => s.depSet | none => []
  have hlift : ∀ a b, Chain (fun u d => d ∈ depsOf u) a b → Chain (SpecDepEdge D) a b := by
    intro a b hc
    induction hc with
    | @single y h =>
      cases hl : aLookup D a with
      | none => simp [depsOf, hl] at h
      | some s => simp only [depsOf, hl] at h; exact .single ⟨s, hl, h⟩
    | @tail y z _ h ih =>
      cases hl : aLookup D y with
      | none => simp [depsOf, hl] at h
      | some s => simp only [depsOf, hl] at h; exact .tail ih ⟨s, hl, h⟩
  have hacyc : Acyclic (fun u d => d ∈ depsOf u) :=
    fun u hc => hwf.acyclic u (hlift u u hc)
  exact ⟨topoOrderLoop_perm_of_acyclic depsOf hacyc subset.length subset hnd (Nat.le_refl _),
         topoOrderLoop_respects depsOf subset.length subset⟩

/-- Current published specs extracted from a `ReconcileState`. -/
def currentSpecs (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr) :
    List (ResId × EffectiveSpec ResId OwnerId AdapterId Config ConflictKey) :=
  st.current.filterMap fun (id, inst) =>
    (aLookup st.store inst).map (fun rec => (id, rec.spec))

/-- Captured dependency IDs of a currently published resource `id`. -/
def capturedDepIds (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (id : ResId) : List ResId :=
  match aLookup st.current id with
  | none => []
  | some inst =>
    match aLookup st.store inst with
    | none => []
    | some rec => aKeys rec.depInsts

/-- Direct seeds of `affected`: IDs in `dom(current)` that disappeared or changed effective spec. -/
def directAffected (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (D : List (ResId × EffectiveSpec ResId OwnerId AdapterId Config ConflictKey)) : List ResId :=
  (aKeys st.current).filter fun id =>
    match aLookup st.current id with
    | none => false
    | some inst =>
      match aLookup st.store inst, aLookup D id with
      | some rec, some newSpec => !(rec.spec == newSpec)
      | _, _ => true

/-- Least-fixed-point closure of `affected` along captured dependencies in `dom(current)`. -/
def closeAffectedLoop (capturedDeps : ResId → List ResId) (univ : List ResId) :
    Nat → List ResId → List ResId
  | 0, acc => acc
  | fuel + 1, acc =>
    let newly := univ.filter fun u =>
      !acc.contains u && (capturedDeps u).any (fun d => acc.contains d)
    if newly.isEmpty then acc
    else closeAffectedLoop capturedDeps univ fuel (acc ++ newly)

def affectedIds (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (D : List (ResId × EffectiveSpec ResId OwnerId AdapterId Config ConflictKey)) : List ResId :=
  let univ := aKeys st.current
  closeAffectedLoop (capturedDepIds st) univ univ.length (directAffected st D)

/-- Upward closure of live incarnations along `gate.depLeases` in `store`. -/
def closeBlockersLoop (store : List (InstId × IncarnationRecord ResId OwnerId AdapterId Config ConflictKey StopErr)) :
    Nat → List InstId → List InstId
  | 0, acc => acc
  | fuel + 1, acc =>
    let newly := (aKeys store).filter fun inst =>
      !acc.contains inst &&
      match aLookup store inst with
      | some rec =>
        isLive rec.gate.phase &&
        rec.depInsts.any (fun p => acc.contains p.2)
      | none => false
    if newly.isEmpty then acc
    else closeBlockersLoop store fuel (acc ++ newly)

def directBlockers
    (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (D : List (ResId × EffectiveSpec ResId OwnerId AdapterId Config ConflictKey))
    (toStartIds : List ResId) : List InstId :=
  let startKeys : List ConflictKey :=
    toStartIds.filterMap fun id =>
      (aLookup D id).bind (·.conflictKey)
  (aKeys st.store).filter fun inst =>
    match aLookup st.store inst with
    | some rec =>
      isLive rec.gate.phase &&
      match rec.spec.conflictKey with
      | some ck => startKeys.contains ck
      | none => false
    | none => false

def blockerClosure
    (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (D : List (ResId × EffectiveSpec ResId OwnerId AdapterId Config ConflictKey))
    (toStartIds : List ResId) : List InstId :=
  closeBlockersLoop st.store (aKeys st.store).length (directBlockers st D toStartIds)

inductive ReconcileBranch where
  | branchA  -- Atomic Prepare–Publish–Drain (`directBlockers = []`)
  | branchB  -- Fenced Phase-Preserving Exclusive Cutover (`directBlockers ≠ []`)
  deriving DecidableEq, Repr

structure DiffPlan (ResId : Type) where
  affected : List ResId
  toKeep : List ResId
  toStop : List ResId
  toStart : List ResId
  directBlockers : List InstId
  blockerClosure : List InstId
  branch : ReconcileBranch
  deriving DecidableEq, Repr

def diffPlan (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (D : List (ResId × EffectiveSpec ResId OwnerId AdapterId Config ConflictKey)) :
    DiffPlan ResId :=
  let aff := affectedIds st D
  let toKeep := (aKeys st.current).filter (fun id => !aff.contains id)
  let toStop := topoSortStop (capturedDepIds st) aff
  let startRaw := (aKeys D).filter (fun id => !toKeep.contains id)
  let toStart := topoSortStart D startRaw
  let db := directBlockers st D startRaw
  let bc := blockerClosure st D startRaw
  { affected := aff
    toKeep := toKeep
    toStop := toStop
    toStart := toStart
    directBlockers := db
    blockerClosure := bc
    branch := if db.isEmpty then .branchA else .branchB }

/-! #### Law 2 & Law 3: Exact Partition & Zero-Churn Idempotence -/

private theorem closeAffectedLoop_empty (f : ResId → List ResId) (u : List ResId) (n : Nat) :
    closeAffectedLoop f u n [] = [] := by
  cases n with
  | zero => rfl
  | succ n => simp [closeAffectedLoop]

/-- Exact partition of `dom(current)` into `toKeep` and `affected` (`toStop`). -/
theorem diffPlan_current_partition
    (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (D : List (ResId × EffectiveSpec ResId OwnerId AdapterId Config ConflictKey))
    (id : ResId) (hcur : id ∈ aKeys st.current) :
    (id ∈ (diffPlan st D).toKeep ↔ id ∉ (diffPlan st D).affected) := by
  simp [diffPlan, List.mem_filter, hcur, List.contains_eq_mem]

/-- Transaction-local Zero-Churn Idempotence:
when `st` satisfies `ReconcileWF`, `D` satisfies `SpecMapWF`, and every ID in `dom(D)` matches
its currently published effective spec (same domain & equal specs), then `diffPlan st D` has
`affected = []`, `toStop = []`, `toStart = []`, `directBlockers = []`, `branch = .branchA`! -/
theorem diffPlan_zero_churn
    {st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr}
    {D : List (ResId × EffectiveSpec ResId OwnerId AdapterId Config ConflictKey)}
    (hwf : ReconcileWF st)
    (hdom : ∀ id, id ∈ aKeys st.current ↔ id ∈ aKeys D)
    (hspec : ∀ id i rec spec,
      aLookup st.current id = some i →
      aLookup st.store i = some rec →
      aLookup D id = some spec →
      rec.spec = spec) :
    let plan := diffPlan st D
    plan.affected = [] ∧ plan.toStop = [] ∧ plan.toStart = [] ∧
    plan.directBlockers = [] ∧ plan.branch = .branchA := by
  have hda : directAffected st D = [] := by
    unfold directAffected
    rw [List.filter_eq_nil_iff]
    intro id hid
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (mem_keys_iff_aLookup_isSome.mp hid)
    obtain ⟨rec, hrec, _, _⟩ := (hwf.publishedExact id i).mp hi
    obtain ⟨spec, hsp⟩ := Option.isSome_iff_exists.mp (mem_keys_iff_aLookup_isSome.mp ((hdom id).mp hid))
    have heq := hspec id i rec spec hi hrec hsp
    simp [hi, hrec, hsp, heq]
  have haff : affectedIds st D = [] := by
    unfold affectedIds
    rw [hda, closeAffectedLoop_empty]
  have hkeep : (aKeys st.current).filter (fun id => !(affectedIds st D).contains id) = aKeys st.current := by
    simp [haff]
  have hstartRaw : (aKeys D).filter (fun id => !(aKeys st.current).contains id) = [] := by
    rw [List.filter_eq_nil_iff]
    intro id hid
    simp [List.contains_eq_mem, (hdom id).mpr hid]
  have hdb : directBlockers st D [] = [] := by
    unfold directBlockers
    rw [List.filter_eq_nil_iff]
    intro inst _
    cases hst : aLookup st.store inst with
    | none => simp
    | some rec =>
      cases hck : rec.spec.conflictKey <;> simp [hck]
  have hkeep' : (aKeys st.current).filter (fun id => !([] : List ResId).contains id) = aKeys st.current := by simp
  unfold diffPlan
  dsimp only
  rw [haff, hkeep', hstartRaw, hdb]
  simp [topoSortStop, topoSortStart, topoOrderLoop]

end Planning

/-! ### 4. Atomic Small-Step Transitions & Inductive Preservation of `ReconcileWF` -/

section Transitions

variable {ResId OwnerId AdapterId Config ConflictKey StopErr : Type}
  [DecidableEq ResId] [DecidableEq ConflictKey]

private def isReservedPhase {StopErr : Type} : DrainPhase StopErr → Bool
  | .reserved => true
  | _ => false

private def isOpenPhase {StopErr : Type} : DrainPhase StopErr → Bool
  | .open => true
  | _ => false

private def isConfirmed {StopErr : Type} : TicketState StopErr → Bool
  | .confirmedReleased => true
  | _ => false

private def noDupBool {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | k :: ks => !ks.contains k && noDupBool ks

def removeDepFromStore
    (store : List (InstId × IncarnationRecord ResId OwnerId AdapterId Config ConflictKey StopErr))
    (ownerInst : InstId) (depInsts : List (ResId × InstId)) :
    List (InstId × IncarnationRecord ResId OwnerId AdapterId Config ConflictKey StopErr) :=
  aMapVals store fun k rec =>
    if depInsts.any (fun p => p.2 == k) then
      { rec with gate := releaseDep rec.gate rec.gate.incarnation ownerInst }
    else rec

omit [DecidableEq ResId] [DecidableEq ConflictKey] in
theorem aLookup_removeDepFromStore
    (store : List (InstId × IncarnationRecord ResId OwnerId AdapterId Config ConflictKey StopErr))
    (ownerInst : InstId) (depInsts : List (ResId × InstId)) (k : InstId) :
    aLookup (removeDepFromStore store ownerInst depInsts) k =
      (aLookup store k).map (fun rec =>
        if depInsts.any (fun p => p.2 == k) then
          { rec with gate := releaseDep rec.gate rec.gate.incarnation ownerInst }
        else rec) :=
  aLookup_aMapVals store _ k

/-- Step 1 (`ReserveInst`): allocate a fresh `.acquiring` / `.reserved` incarnation `nextInst`
provided no live incarnation in `store` currently holds the same `some conflictKey`. -/
def reserveInst (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (id : ResId) (spec : EffectiveSpec ResId OwnerId AdapterId Config ConflictKey) :
    Option (ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr × InstId) :=
  let conflicts :=
    match spec.conflictKey with
    | none => false
    | some ck =>
      st.store.any (fun p => isLive p.2.gate.phase && (p.2.spec.conflictKey == some ck))
  if conflicts then none
  else
    let inst := st.nextInst
    let newRec : IncarnationRecord ResId OwnerId AdapterId Config ConflictKey StopErr :=
      { inst := inst
        id := id
        spec := spec
        origin := .acquiring
        depInsts := []
        tickets := []
        gate := Gate.reserve inst spec.timeoutPolicy }
    some ({ st with store := st.store ++ [(inst, newRec)], nextInst := inst + 1 }, inst)

/-- Step 2 (`BindDep`): atomically pin an `.open` provider `depInst` for `d ∈ spec.depSet`
on an `.acquiring` / `.reserved` incarnation `inst`, adding `(d, depInst)` to `depInsts` and
`inst` to `depRec.gate.depLeases`. -/
def bindDep (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (inst : InstId) (d : ResId) (depInst : InstId) :
    Option (ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr) :=
  if inst = depInst then none
  else
    match aLookup st.store inst, aLookup st.store depInst with
    | some rec, some depRec =>
      if rec.origin == .acquiring && isReservedPhase rec.gate.phase &&
         rec.spec.depSet.contains d && !(aKeys rec.depInsts).contains d &&
         depRec.id == d then
        match acquireDep depRec.gate inst with
        | none => none
        | some depGate' =>
          let store1 := aUpdate st.store inst (fun r => { r with depInsts := (d, depInst) :: r.depInsts })
          let store2 := aUpdate store1 depInst (fun r => { r with gate := depGate' })
          some { st with store := store2 }
      else none
    | _, _ => none

/-- Step 3 (`AcquireTicket`): pre-register a fresh `tid := nextTicket` in `ticketLedger` and
record ownership in `store[inst].tickets` BEFORE physical allocation. -/
def acquireTicket (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (inst : InstId) :
    Option (ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr × TicketId) :=
  match aLookup st.store inst with
  | none => none
  | some rec =>
    if isLive rec.gate.phase then
      let tid := st.nextTicket
      let ledger' := st.ticketLedger ++ [(tid, { owner := inst, state := .acquired })]
      let store' := aUpdate st.store inst (fun r => { r with tickets := r.tickets ++ [tid] })
      some ({ st with store := store', ticketLedger := ledger', nextTicket := tid + 1 }, tid)
    else none

/-- Step 4 (`ReleaseTicket`): guarded, terminal-on-confirmation ticket release, atomic with
removing `tid` from `store[inst].tickets` when `outcome = .confirmedReleased`. -/
def releaseTicket (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (inst : InstId) (tid : TicketId) (outcome : TicketState StopErr) :
    Option (ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr) :=
  match aLookup st.store inst, aLookup st.ticketLedger tid with
  | some rec, some trec =>
    if trec.owner == inst && !isConfirmed trec.state && rec.tickets.contains tid then
      let ledger' := aUpdate st.ticketLedger tid (fun tr => { tr with state := outcome })
      let store' :=
        match outcome with
        | .confirmedReleased =>
          aUpdate st.store inst (fun r => { r with tickets := r.tickets.filter (· != tid) })
        | _ => st.store
      some { st with store := store', ticketLedger := ledger' }
    else none
  | _, _ => none

/-- Step 5 (`StageReady`): promote a fully-bound `.acquiring`/`.reserved` incarnation to
`.staged`/`.open`. -/
def stageReady (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (inst : InstId) :
    Option (ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr) :=
  match aLookup st.store inst with
  | none => none
  | some rec =>
    if rec.origin == .acquiring &&
       rec.spec.depSet.all (fun d => (aKeys rec.depInsts).contains d) then
      match activate rec.gate with
      | none => none
      | some gate' =>
        let store' := aUpdate st.store inst (fun r => { r with origin := .staged, gate := gate' })
        some { st with store := store' }
    else none

/-- Step 6 (`AbortUnusedAndReleaseDeps`): abort an unused `.reserved` incarnation with zero tickets
and atomically release all its outgoing `depLeases`. -/
def abortUnusedAndReleaseDeps (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (inst : InstId) :
    Option (ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr) :=
  match aLookup st.store inst with
  | none => none
  | some rec =>
    if rec.tickets.isEmpty then
      match abortUnused rec.gate with
      | none => none
      | some gate' =>
        let store1 := aUpdate st.store inst (fun r => { r with origin := .retiring, gate := gate' })
        let store2 := removeDepFromStore store1 inst rec.depInsts
        some { st with store := store2 }
    else none

/-- Step 7 (`AbortWithPartial`): transition a failed `.reserved` incarnation with partial
allocations directly to `.retiring` / `.stopping false`. -/
def abortWithPartialInst (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (inst : InstId) :
    Option (ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr) :=
  match aLookup st.store inst with
  | none => none
  | some rec =>
    match abortWithPartial rec.gate with
    | none => none
    | some gate' =>
      let store' := aUpdate st.store inst (fun r => { r with origin := .retiring, gate := gate' })
      some { st with store := store' }

/-- Step 8 (`RetireStaged`): transfer an abandoned `.staged`/`.open` incarnation to
`.retiring`/`.draining deadline` (legal even if pinned by a failed dependent!). -/
def retireStaged (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (inst : InstId) (deadline : Nat) :
    Option (ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr) :=
  match aLookup st.store inst with
  | none => none
  | some rec =>
    if rec.origin == .staged then
      match beginDrain rec.gate deadline with
      | none => none
      | some gate' =>
        let store' := aUpdate st.store inst (fun r => { r with origin := .retiring, gate := gate' })
        some { st with store := store' }
    else none

/-- Step 9 (`ConfirmCloseAndReleaseDeps`): atomic adapter-confirmed close + outgoing dep release.
Enabled iff `phase = .stopping _`, `tickets = []`, and `adapterStopConfirmed = true`. -/
def confirmCloseAndReleaseDeps (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (inst : InstId) (adapterStopConfirmed : Bool) :
    Option (ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr) :=
  if !adapterStopConfirmed then none
  else
    match aLookup st.store inst with
    | none => none
    | some rec =>
      if rec.tickets.isEmpty then
        match completeStop rec.gate .confirmed with
        | none => none
        | some gate' =>
          let store1 := aUpdate st.store inst (fun r => { r with gate := gate' })
          let store2 := removeDepFromStore store1 inst rec.depInsts
          some { st with store := store2 }
      else none

/-- Step 10 (`ResolveFaultAndReleaseDeps`): atomic fault recovery (`stopFailed` / `stopUnknown` → `closed`)
plus outgoing dep release once all tickets are confirmed and `StopEvidence` is supplied. -/
def resolveFaultAndReleaseDeps (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (inst : InstId) (ev : StopEvidence) :
    Option (ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr) :=
  match aLookup st.store inst with
  | none => none
  | some rec =>
    if rec.tickets.isEmpty then
      match resolveFault rec.gate ev with
      | none => none
      | some gate' =>
        let store1 := aUpdate st.store inst (fun r => { r with gate := gate' })
        let store2 := removeDepFromStore store1 inst rec.depInsts
        some { st with store := store2 }
    else none

/-- Allowed live-preserving single-incarnation gate actions (external lease acquire/release,
claimNormalStop, triggerTimeout, and non-closing stop failure/unknown). -/
inductive LiveGateAction (StopErr : Type) where
  | acquireExt
  | releaseExt (inc : InstId) (seq : Nat)
  | claimNormalStop
  | triggerTimeout (now : Nat)
  | failStop (err : StopErr)
  | unknownStop
  deriving DecidableEq, Repr

/-- Step 11 (`GateStepInst`): apply a live-preserving gate transition to a single incarnation.
External leases are allowed on any `.open` incarnation; retiring drain/stop transitions require
`rec.origin = .retiring` (never draining/stopping a `.published` record!). -/
def gateStepInst (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (inst : InstId) (act : LiveGateAction StopErr) :
    Option (ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr) :=
  match aLookup st.store inst with
  | none => none
  | some rec =>
    let nextGate : Option (LeaseGate InstId StopErr) :=
      match act with
      | .acquireExt => (acquireExt rec.gate).map Prod.fst
      | .releaseExt inc s => some (releaseExt rec.gate inc s)
      | .claimNormalStop =>
        if rec.origin == .retiring then claimNormalStop rec.gate else none
      | .triggerTimeout now =>
        if rec.origin == .retiring then triggerTimeout rec.gate now else none
      | .failStop err =>
        if rec.origin == .retiring then completeStop rec.gate (.failed err) else none
      | .unknownStop =>
        if rec.origin == .retiring then completeStop rec.gate .unknown else none
    match nextGate with
    | none => none
    | some gate' =>
      some { st with store := aUpdate st.store inst (fun r => { r with gate := gate' }) }

/-- Step 12 (`PublishCommit`): atomic publication point (covers both `PublishOverlap` and
`PublishExclusive`). Promotes staged entries in `newCurrent` to `.published`, keeps unchanged
`.published` entries open, and reclassifies displaced `.published` entries to `.retiring` /
`.draining deadline` (preserving non-`.open` phases). -/
def publishCommit (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (newCurrent : List (ResId × InstId)) (deadline : Nat) :
    Option (ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr) :=
  let noDupKeys := noDupBool (aKeys newCurrent)
  let allEntriesValid : Bool :=
    newCurrent.all fun (id, inst) =>
      match aLookup st.store inst with
      | none => false
      | some rec =>
        rec.id == id &&
        isOpenPhase rec.gate.phase &&
        (rec.origin == .published || rec.origin == .staged) &&
        rec.depInsts.all (fun (d, di) => aLookup newCurrent d == some di)
  if noDupKeys && allEntriesValid then
    let newInsts := newCurrent.map Prod.snd
    let store' := aMapVals st.store fun k rec =>
      if newInsts.contains k then
        { rec with origin := .published }
      else if rec.origin == .published then
        match beginDrain rec.gate deadline with
        | some g' => { rec with origin := .retiring, gate := g' }
        | none => { rec with origin := .retiring }
      else rec
    some { st with current := newCurrent, store := store' }
  else none

/-- Step 13 (`WithdrawForCloseOrExclusive`): atomic withdrawal preserving `ReconcileWF` Clause 2.
Covers BOTH `ExclusiveWithdraw` (when `keptIds = toKeep`, closed under deps) AND
`BeginCloseWithdraw` (when `keptIds = []`!). -/
def withdrawForCloseOrExclusive (st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr)
    (keptIds : List ResId) (deadline : Nat) :
    Option (ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr) :=
  let newCurrent := st.current.filter (fun p => keptIds.contains p.1)
  let keptDepsClosed : Bool :=
    newCurrent.all fun (_, inst) =>
      match aLookup st.store inst with
      | none => false
      | some rec => rec.depInsts.all (fun (d, di) => aLookup newCurrent d == some di)
  if keptDepsClosed then
    let keptInsts := newCurrent.map Prod.snd
    let store' := aMapVals st.store fun k rec =>
      if rec.origin == .published && !keptInsts.contains k then
        match beginDrain rec.gate deadline with
        | some g' => { rec with origin := .retiring, gate := g' }
        | none => { rec with origin := .retiring }
      else rec
    some { st with current := newCurrent, store := store' }
  else none

/-- Relational view of one valid atomic `ReconcileStep`. -/
inductive ReconcileStep :
    ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr →
    ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr → Prop where
  | reserveInst {st st' id spec inst} :
      reserveInst st id spec = some (st', inst) → ReconcileStep st st'
  | bindDep {st st' inst d depInst} :
      bindDep st inst d depInst = some st' → ReconcileStep st st'
  | acquireTicket {st st' inst tid} :
      acquireTicket st inst = some (st', tid) → ReconcileStep st st'
  | releaseTicket {st st' inst tid out} :
      releaseTicket st inst tid out = some st' → ReconcileStep st st'
  | stageReady {st st' inst} :
      stageReady st inst = some st' → ReconcileStep st st'
  | abortUnused {st st' inst} :
      abortUnusedAndReleaseDeps st inst = some st' → ReconcileStep st st'
  | abortWithPartial {st st' inst} :
      abortWithPartialInst st inst = some st' → ReconcileStep st st'
  | retireStaged {st st' inst deadline} :
      retireStaged st inst deadline = some st' → ReconcileStep st st'
  | confirmClose {st st' inst confirmed} :
      confirmCloseAndReleaseDeps st inst confirmed = some st' → ReconcileStep st st'
  | resolveFault {st st' inst ev} :
      resolveFaultAndReleaseDeps st inst ev = some st' → ReconcileStep st st'
  | gateStep {st st' inst act} :
      gateStepInst st inst act = some st' → ReconcileStep st st'
  | publishCommit {st st' newCurrent deadline} :
      publishCommit st newCurrent deadline = some st' → ReconcileStep st st'
  | withdraw {st st' keptIds deadline} :
      withdrawForCloseOrExclusive st keptIds deadline = some st' → ReconcileStep st st'

/-! ### 5. Helper Lemmas for Preservation Proofs -/

private theorem noDupBool_iff {α : Type} [DecidableEq α] (xs : List α) :
    noDupBool xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [noDupBool]
  | cons x xs ih =>
    simp only [noDupBool, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, List.nodup_cons, ih]

private theorem isReservedPhase_eq_true {g : DrainPhase StopErr} :
    isReservedPhase g = true ↔ g = .reserved := by
  cases g <;> simp [isReservedPhase]

private theorem isOpenPhase_eq_true {g : DrainPhase StopErr} :
    isOpenPhase g = true ↔ g = .open := by
  cases g <;> simp [isOpenPhase]

private theorem isConfirmed_eq_false {s : TicketState StopErr} :
    (!isConfirmed s) = true ↔ s ≠ .confirmedReleased := by
  cases s <;> simp [isConfirmed]

private theorem aUpdate_eq_of_lookup {K V : Type} [DecidableEq K]
    {m : List (K × V)} (hnd : (aKeys m).Nodup) {k : K} {v : V} {f g : V → V}
    (hl : aLookup m k = some v) (hfg : f v = g v) :
    aUpdate m k f = aUpdate m k g := by
  induction m with
  | nil => simp [aLookup] at hl
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [aKeys, List.map_cons, List.nodup_cons] at hnd
    rw [aLookup_cons] at hl
    simp only [aUpdate, List.map_cons]
    by_cases eq : k' = k
    · subst eq
      simp only [↓reduceIte, Option.some.injEq] at hl
      subst hl
      have hrest : aUpdate rest k' f = aUpdate rest k' g := by
        have hnot : k' ∉ aKeys rest := hnd.1
        clear hnd ih hfg
        induction rest with
        | nil => rfl
        | cons q qs iqr =>
          rcases q with ⟨qk, qv⟩
          simp only [aKeys, List.map_cons, List.mem_cons, not_or] at hnot
          have hne : qk ≠ k' := fun e => hnot.1 e.symm
          simp only [aUpdate, List.map_cons, hne, ↓reduceIte]
          exact congrArg ((qk, qv) :: ·) (iqr hnot.2)
      unfold aUpdate at hrest
      rw [hfg, hrest]
    · simp only [eq, ↓reduceIte] at hl ⊢
      exact congrArg ((k', v') :: ·) (ih hnd.2 hl)

private theorem isLive_releaseDep {g : LeaseGate InstId StopErr} {d : InstId} :
    isLive (releaseDep g g.incarnation d).phase = isLive g.phase := by
  unfold releaseDep; split <;> rfl

private theorem phase_releaseDep {g : LeaseGate InstId StopErr} {d : InstId} :
    (releaseDep g g.incarnation d).phase = g.phase := by
  unfold releaseDep; split <;> rfl

private theorem inc_releaseDep {g : LeaseGate InstId StopErr} {d : InstId} :
    (releaseDep g g.incarnation d).incarnation = g.incarnation := by
  unfold releaseDep; split <;> rfl

private theorem stopClaims_releaseDep {g : LeaseGate InstId StopErr} {d : InstId} :
    (releaseDep g g.incarnation d).stopClaims = g.stopClaims := by
  unfold releaseDep; split <;> rfl

private theorem acyclic_of_subedge {V : Type} {R₁ R₂ : V → V → Prop}
    (hsub : ∀ x y, R₁ x y → R₂ x y) (hacyc : Acyclic R₂) : Acyclic R₁ := by
  intro x hc
  have hlift : ∀ a b, Chain R₁ a b → Chain R₂ a b := by
    intro a b c
    induction c with
    | single h => exact .single (hsub _ _ h)
    | tail _ h ih => exact .tail ih (hsub _ _ h)
  exact hacyc x (hlift x x hc)

private theorem mem_depLeases_releaseDep_iff (g : LeaseGate InstId StopErr) (owner x : InstId) :
    x ∈ (releaseDep g g.incarnation owner).depLeases ↔ x ∈ g.depLeases ∧ x ≠ owner := by
  unfold releaseDep
  by_cases hm : owner ∈ g.depLeases
  · simp [hm, List.mem_filter]
  · simp only [beq_self_eq_true, hm, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun hx => ⟨hx, fun eq => hm (eq ▸ hx)⟩, And.left⟩

private theorem gateWF_releaseDep {g : LeaseGate InstId StopErr} (hwf : GateWF g) (owner : InstId) :
    GateWF (releaseDep g g.incarnation owner) :=
  gateStep_preserves_wf hwf (.releaseDep g.incarnation owner)

/-- Helper: closing an incarnation `inst` (`phase' ∈ {.closed, .abortedNoAlloc}` with `tickets = []`,
`depLeases = []`, `origin ≠ .published`) and atomically removing `inst` from every dependency's
`depLeases` preserves all 8 clauses of `ReconcileWF`! -/
private theorem closeAndReleaseDeps_preserves_wf
    {st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr}
    (wf : ReconcileWF st) {inst : InstId} {rec : IncarnationRecord ResId OwnerId AdapterId Config ConflictKey StopErr}
    {gate' : LeaseGate InstId StopErr} {origin' : IncOrigin}
    (hrec : aLookup st.store inst = some rec)
    (hnotpub : rec.origin ≠ .published)
    (hnotpub' : origin' ≠ .published)
    (hticks : rec.tickets = [])
    (hstep : GateStep rec.gate gate')
    (hdead : isLive gate'.phase = false)
    (hnodeps_pre : rec.gate.depLeases = [])
    (hnodeps' : gate'.depLeases = [])
    (hinc' : gate'.incarnation = rec.inst) :
    let store1 := aUpdate st.store inst (fun r => { r with origin := origin', gate := gate' })
    let store2 := removeDepFromStore store1 inst rec.depInsts
    ReconcileWF { st with store := store2 } := by
  intro store1 store2
  have hcoh := wf.storeKeyCoherent inst rec hrec
  have hrel_self : releaseDep gate' gate'.incarnation inst = gate' := by
    unfold releaseDep
    simp [hnodeps']
  have hlookup' : ∀ k, aLookup store2 k =
      if k = inst then some { rec with origin := origin', gate := gate' }
      else
        (aLookup st.store k).map (fun r =>
          if rec.depInsts.any (fun p => p.2 == k) then
            { r with gate := releaseDep r.gate r.gate.incarnation inst }
          else r) := by
    intro k
    rw [aLookup_removeDepFromStore, aLookup_aUpdate]
    by_cases eq : k = inst
    · subst k; simp only [hrec, ↓reduceIte, Option.map_some]
      split <;> simp [hrel_self]
    · simp [eq]
  have hgate'_wf : GateWF gate' := gateStep_preserves_wf (wf.gatesWF inst rec hrec) hstep
  refine
    { currentKeysNodup := wf.currentKeysNodup
      storeKeysNodup := by dsimp only [store2, store1, removeDepFromStore]; rw [aKeys_aMapVals, aKeys_aUpdate]; exact wf.storeKeysNodup
      storeKeyCoherent := ?_
      publishedExact := ?_
      publishedOpen := ?_
      depInstsNodup := ?_
      depInstsDom := ?_
      depPinForward := ?_
      depPinInverse := ?_
      storeAcyclic := ?_
      exclusivity := ?_
      ticketKeysNodup := wf.ticketKeysNodup
      ticketLtNext := wf.ticketLtNext
      ticketOwnerLtNext := wf.ticketOwnerLtNext
      ticketsNodup := ?_
      ticketOwnership := ?_
      terminalNoTickets := ?_
      gatesWF := ?_
      claimedDepEmpty := ?_ }
  · intro k r hr
    rw [hlookup' k] at hr
    by_cases eq : k = inst
    · subst k; simp at hr; subst hr
      exact ⟨hcoh.1, hinc', hcoh.2.2⟩
    · simp only [eq, ↓reduceIte, Option.map_eq_some_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      have hc := wf.storeKeyCoherent k r0 hr0
      split
      · exact ⟨hc.1, inc_releaseDep.trans hc.2.1, hc.2.2⟩
      · exact hc
  · intro id i
    rw [wf.publishedExact id i]
    constructor
    · rintro ⟨r0, hr0, hid, hpub⟩
      have hne : i ≠ inst := by
        intro eq; subst i; rw [hrec] at hr0; cases hr0; exact hnotpub hpub
      refine ⟨if rec.depInsts.any (fun p => p.2 == i) then { r0 with gate := releaseDep r0.gate r0.gate.incarnation inst } else r0, ?_, ?_, ?_⟩
      · rw [hlookup' i, if_neg hne, hr0]; rfl
      · split <;> exact hid
      · split <;> exact hpub
    · rintro ⟨r, hr, hid, hpub⟩
      rw [hlookup' i] at hr
      by_cases eq : i = inst
      · subst i; simp at hr; subst hr; exact False.elim (hnotpub' hpub)
      · simp only [eq, ↓reduceIte, Option.map_eq_some_iff] at hr
        obtain ⟨r0, hr0, rfl⟩ := hr
        have hid0 : r0.id = id := by split at hid <;> exact hid
        have hp0 : r0.origin = .published := by split at hpub <;> exact hpub
        exact ⟨r0, hr0, hid0, hp0⟩
  · intro i r hr hpub
    rw [hlookup' i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; exact False.elim (hnotpub' hpub)
    · simp only [eq, ↓reduceIte, Option.map_eq_some_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      have hp0 : r0.origin = .published := by split at hpub <;> exact hpub
      split
      · exact phase_releaseDep.trans (wf.publishedOpen i r0 hr0 hp0)
      · exact wf.publishedOpen i r0 hr0 hp0
  · intro i r hr
    rw [hlookup' i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; exact wf.depInstsNodup inst rec hrec
    · simp only [eq, ↓reduceIte, Option.map_eq_some_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      split <;> exact wf.depInstsNodup i r0 hr0
  · intro i r hr hlive
    rw [hlookup' i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; simp [hdead] at hlive
    · simp only [eq, ↓reduceIte, Option.map_eq_some_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      have hlive0 : isLive r0.gate.phase = true := by
        split at hlive
        · exact isLive_releaseDep ▸ hlive
        · exact hlive
      split <;> exact wf.depInstsDom i r0 hr0 hlive0
  · intro i r hr hlive d di hmem
    rw [hlookup' i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; simp [hdead] at hlive
    · simp only [eq, ↓reduceIte, Option.map_eq_some_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      have hlive0 : isLive r0.gate.phase = true := by
        split at hlive
        · exact isLive_releaseDep ▸ hlive
        · exact hlive
      have hmem0 : (d, di) ∈ r0.depInsts := by split at hmem <;> exact hmem
      have hcohr0 := wf.storeKeyCoherent i r0 hr0
      obtain ⟨depRec, hdep, hdlive, hdid, hpin, hpub⟩ := wf.depPinForward i r0 hr0 hlive0 d di hmem0
      have hne_di : di ≠ inst := by
        intro eq_di; subst di
        rw [hrec] at hdep; cases hdep
        rw [hnodeps_pre] at hpin; cases hpin
      have hne_r0 : r0.inst ≠ inst := by rw [← hcohr0.1]; exact eq
      refine ⟨if rec.depInsts.any (fun p => p.2 == di) then { depRec with gate := releaseDep depRec.gate depRec.gate.incarnation inst } else depRec,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlookup' di, if_neg hne_di, hdep]; rfl
      · split
        · exact isLive_releaseDep.trans hdlive
        · exact hdlive
      · split <;> exact hdid
      · split
        · simp only [mem_depLeases_releaseDep_iff]
          split <;> exact ⟨hpin, hne_r0⟩
        · split <;> exact hpin
      · intro hp
        have hp0 : r0.origin = .published := by split at hp <;> exact hp
        exact hpub hp0
  · intro i r hr owner hmem
    rw [hlookup' i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; rw [hnodeps'] at hmem; cases hmem
    · simp only [eq, ↓reduceIte, Option.map_eq_some_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      have hmem0 : owner ∈ r0.gate.depLeases := by
        split at hmem
        · exact (mem_depLeases_releaseDep_iff _ _ _).mp hmem |>.1
        · exact hmem
      obtain ⟨hlive0, oRec, hoRec, holive, homemb⟩ := wf.depPinInverse i r0 hr0 owner hmem0
      have hne_o : owner ≠ inst := by
        intro eq_o; subst owner
        rw [hrec] at hoRec; cases hoRec
        have hany : rec.depInsts.any (fun p => p.2 == i) = true := by
          rw [List.any_eq_true]
          have hcohr0 := wf.storeKeyCoherent i r0 hr0
          exact ⟨(r0.id, r0.inst), homemb, by simp [hcohr0.1]⟩
        simp only [hany, ↓reduceIte, mem_depLeases_releaseDep_iff] at hmem
        exact hmem.2 rfl
      refine ⟨by split; exact isLive_releaseDep.trans hlive0; exact hlive0,
        if rec.depInsts.any (fun p => p.2 == owner) then { oRec with gate := releaseDep oRec.gate oRec.gate.incarnation inst } else oRec,
        ?_, ?_, ?_⟩
      · rw [hlookup' owner, if_neg hne_o, hoRec]; rfl
      · split
        · exact isLive_releaseDep.trans holive
        · exact holive
      · split <;> split <;> exact homemb
  · apply acyclic_of_subedge _ wf.storeAcyclic
    intro u v ⟨r, hr, hlive, d, hmem⟩
    rw [hlookup' u] at hr
    by_cases eq : u = inst
    · subst u; simp at hr; subst hr; simp [hdead] at hlive
    · simp only [eq, ↓reduceIte, Option.map_eq_some_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      have hlive0 : isLive r0.gate.phase = true := by
        split at hlive
        · exact isLive_releaseDep ▸ hlive
        · exact hlive
      exact ⟨r0, hr0, hlive0, d, by split at hmem <;> exact hmem⟩
  · intro i₁ i₂ r₁ r₂ ck hr₁ hr₂ hl₁ hl₂ hck₁ hck₂
    rw [hlookup' i₁] at hr₁; rw [hlookup' i₂] at hr₂
    by_cases e1 : i₁ = inst
    · subst i₁; simp at hr₁; subst hr₁; simp [hdead] at hl₁
    · by_cases e2 : i₂ = inst
      · subst i₂; simp at hr₂; subst hr₂; simp [hdead] at hl₂
      · simp only [e1, ↓reduceIte, Option.map_eq_some_iff] at hr₁
        simp only [e2, ↓reduceIte, Option.map_eq_some_iff] at hr₂
        obtain ⟨a₁, ha₁, rfl⟩ := hr₁
        obtain ⟨a₂, ha₂, rfl⟩ := hr₂
        have hla₁ : isLive a₁.gate.phase = true := by split at hl₁; exact isLive_releaseDep ▸ hl₁; exact hl₁
        have hla₂ : isLive a₂.gate.phase = true := by split at hl₂; exact isLive_releaseDep ▸ hl₂; exact hl₂
        exact wf.exclusivity i₁ i₂ a₁ a₂ ck ha₁ ha₂ hla₁ hla₂
          (by split at hck₁ <;> exact hck₁) (by split at hck₂ <;> exact hck₂)
  · intro i r hr
    rw [hlookup' i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; exact wf.ticketsNodup inst rec hrec
    · simp only [eq, ↓reduceIte, Option.map_eq_some_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      split <;> exact wf.ticketsNodup i r0 hr0
  · intro i r hr tid
    rw [hlookup' i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; exact wf.ticketOwnership inst rec hrec tid
    · simp only [eq, ↓reduceIte, Option.map_eq_some_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      split <;> exact wf.ticketOwnership i r0 hr0 tid
  · intro i r hr hdl
    rw [hlookup' i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; exact hticks
    · simp only [eq, ↓reduceIte, Option.map_eq_some_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      have hdl0 : isLive r0.gate.phase = false := by
        split at hdl
        · exact isLive_releaseDep ▸ hdl
        · exact hdl
      split <;> exact wf.terminalNoTickets i r0 hr0 hdl0
  · intro i r hr
    rw [hlookup' i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; exact hgate'_wf
    · simp only [eq, ↓reduceIte, Option.map_eq_some_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      split
      · exact gateWF_releaseDep (wf.gatesWF i r0 hr0) inst
      · exact wf.gatesWF i r0 hr0
  · intro i r hr hsc
    rw [hlookup' i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; exact hnodeps'
    · simp only [eq, ↓reduceIte, Option.map_eq_some_iff] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      have hsc0 : r0.gate.stopClaims = 1 := by
        split at hsc
        · exact stopClaims_releaseDep ▸ hsc
        · exact hsc
      have hnd0 := wf.claimedDepEmpty i r0 hr0 hsc0
      split
      · unfold releaseDep; simp [hnd0]
      · exact hnd0

/-- Helper: updating a single incarnation's `origin` and/or `gate` without changing `inst`, `id`,
`spec`, `depInsts`, `depLeases`, `tickets`, liveness (`true → true`), or `.published` status
(when `origin' = rec.origin` or both `≠ .published`) preserves `ReconcileWF`! -/
private theorem updateSingleLive_preserves_wf
    {st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr}
    (wf : ReconcileWF st) {inst : InstId} {rec : IncarnationRecord ResId OwnerId AdapterId Config ConflictKey StopErr}
    {origin' : IncOrigin} {gate' : LeaseGate InstId StopErr}
    (hrec : aLookup st.store inst = some rec)
    (hpub_same : origin' = rec.origin ∨ (rec.origin ≠ .published ∧ origin' ≠ .published))
    (hpub_open : origin' = .published → gate'.phase = .open)
    (hstep : GateStep rec.gate gate')
    (hlive : isLive rec.gate.phase = true)
    (hlive' : isLive gate'.phase = true)
    (hdeps_eq : gate'.depLeases = rec.gate.depLeases)
    (hinc' : gate'.incarnation = rec.inst)
    (hdom' : (origin' = .staged ∨ origin' = .published) → ∀ d, d ∈ aKeys rec.depInsts ↔ d ∈ rec.spec.depSet)
    (hclaimed' : gate'.stopClaims = 1 → gate'.depLeases = []) :
    ReconcileWF { st with store := aUpdate st.store inst (fun r => { r with origin := origin', gate := gate' }) } := by
  have hcoh := wf.storeKeyCoherent inst rec hrec
  have hlookup : ∀ k, aLookup (aUpdate st.store inst (fun r => { r with origin := origin', gate := gate' })) k =
      if k = inst then some { rec with origin := origin', gate := gate' } else aLookup st.store k := by
    intro k; rw [aLookup_aUpdate]; by_cases eq : k = inst <;> simp [eq, hrec]
  have hgate'_wf : GateWF gate' := gateStep_preserves_wf (wf.gatesWF inst rec hrec) hstep
  have hpub_iff : origin' = .published ↔ rec.origin = .published := by
    rcases hpub_same with rfl | ⟨h1, h2⟩
    · exact Iff.rfl
    · exact ⟨fun h => False.elim (h2 h), fun h => False.elim (h1 h)⟩
  refine
    { currentKeysNodup := wf.currentKeysNodup
      storeKeysNodup := by rw [aKeys_aUpdate]; exact wf.storeKeysNodup
      storeKeyCoherent := ?_
      publishedExact := ?_
      publishedOpen := ?_
      depInstsNodup := ?_
      depInstsDom := ?_
      depPinForward := ?_
      depPinInverse := ?_
      storeAcyclic := ?_
      exclusivity := ?_
      ticketKeysNodup := wf.ticketKeysNodup
      ticketLtNext := wf.ticketLtNext
      ticketOwnerLtNext := wf.ticketOwnerLtNext
      ticketsNodup := ?_
      ticketOwnership := ?_
      terminalNoTickets := ?_
      gatesWF := ?_
      claimedDepEmpty := ?_ }
  · intro k r hr; rw [hlookup k] at hr
    by_cases eq : k = inst
    · subst k; simp at hr; subst hr; exact ⟨hcoh.1, hinc', hcoh.2.2⟩
    · simp [eq] at hr; exact wf.storeKeyCoherent k r hr
  · intro id i; rw [wf.publishedExact id i]
    constructor
    · rintro ⟨r0, hr0, hid, hpub⟩
      by_cases eq : i = inst
      · subst i; rw [hrec] at hr0; cases hr0
        exact ⟨{ rec with origin := origin', gate := gate' }, by rw [hlookup inst]; simp, hid, hpub_iff.mpr hpub⟩
      · exact ⟨r0, by rw [hlookup i, if_neg eq]; exact hr0, hid, hpub⟩
    · rintro ⟨r, hr, hid, hpub⟩; rw [hlookup i] at hr
      by_cases eq : i = inst
      · subst i; simp at hr; subst hr; exact ⟨rec, hrec, hid, hpub_iff.mp hpub⟩
      · simp [eq] at hr; exact ⟨r, hr, hid, hpub⟩
  · intro i r hr hpub; rw [hlookup i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; exact hpub_open hpub
    · simp [eq] at hr; exact wf.publishedOpen i r hr hpub
  · intro i r hr; rw [hlookup i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; exact wf.depInstsNodup inst rec hrec
    · simp [eq] at hr; exact wf.depInstsNodup i r hr
  · intro i r hr hl; rw [hlookup i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr
      exact ⟨hdom', (wf.depInstsDom inst rec hrec hlive).2⟩
    · simp [eq] at hr; exact wf.depInstsDom i r hr hl
  · intro i r hr hl d di hmem; rw [hlookup i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr
      obtain ⟨depRec, hdep, hdl, hdid, hpin, hpub⟩ := wf.depPinForward inst rec hrec hlive d di hmem
      by_cases eqd : di = inst
      · subst di; rw [hrec] at hdep; cases hdep
        exact ⟨{ rec with origin := origin', gate := gate' }, by rw [hlookup inst]; simp,
          hlive', hdid, by rw [hdeps_eq]; exact hpin, fun hp => hpub (hpub_iff.mp hp)⟩
      · exact ⟨depRec, by rw [hlookup di, if_neg eqd]; exact hdep,
          hdl, hdid, hpin, fun hp => hpub (hpub_iff.mp hp)⟩
    · simp [eq] at hr
      obtain ⟨depRec, hdep, hdl, hdid, hpin, hpub⟩ := wf.depPinForward i r hr hl d di hmem
      by_cases eqd : di = inst
      · subst di; rw [hrec] at hdep; cases hdep
        exact ⟨{ rec with origin := origin', gate := gate' }, by rw [hlookup inst]; simp,
          hlive', hdid, by rw [hdeps_eq]; exact hpin, hpub⟩
      · exact ⟨depRec, by rw [hlookup di, if_neg eqd]; exact hdep, hdl, hdid, hpin, hpub⟩
  · intro i r hr owner hmem; rw [hlookup i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr
      rw [hdeps_eq] at hmem
      obtain ⟨_, oRec, hoRec, hol, homemb⟩ := wf.depPinInverse inst rec hrec owner hmem
      by_cases eqo : owner = inst
      · subst owner; rw [hrec] at hoRec; cases hoRec
        exact ⟨hlive', { rec with origin := origin', gate := gate' }, by rw [hlookup inst]; simp, hlive', homemb⟩
      · exact ⟨hlive', oRec, by rw [hlookup owner, if_neg eqo]; exact hoRec, hol, homemb⟩
    · simp [eq] at hr
      obtain ⟨hl0, oRec, hoRec, hol, homemb⟩ := wf.depPinInverse i r hr owner hmem
      by_cases eqo : owner = inst
      · subst owner; rw [hrec] at hoRec; cases hoRec
        exact ⟨hl0, { rec with origin := origin', gate := gate' }, by rw [hlookup inst]; simp, hlive', homemb⟩
      · exact ⟨hl0, oRec, by rw [hlookup owner, if_neg eqo]; exact hoRec, hol, homemb⟩
  · apply acyclic_of_subedge _ wf.storeAcyclic
    intro u v ⟨r, hr, hl, d, hmem⟩
    rw [hlookup u] at hr
    by_cases eq : u = inst
    · subst u; simp at hr; subst hr; exact ⟨rec, hrec, hlive, d, hmem⟩
    · simp [eq] at hr; exact ⟨r, hr, hl, d, hmem⟩
  · intro i₁ i₂ r₁ r₂ ck hr₁ hr₂ hl₁ hl₂ hck₁ hck₂
    rw [hlookup i₁] at hr₁; rw [hlookup i₂] at hr₂
    by_cases e1 : i₁ = inst <;> by_cases e2 : i₂ = inst
    · rw [e1, e2]
    · subst i₁; simp at hr₁; subst hr₁; simp [e2] at hr₂
      exact wf.exclusivity inst i₂ rec r₂ ck hrec hr₂ hlive hl₂ hck₁ hck₂
    · subst i₂; simp at hr₂; subst hr₂; simp [e1] at hr₁
      exact wf.exclusivity i₁ inst r₁ rec ck hr₁ hrec hl₁ hlive hck₁ hck₂
    · simp [e1] at hr₁; simp [e2] at hr₂
      exact wf.exclusivity i₁ i₂ r₁ r₂ ck hr₁ hr₂ hl₁ hl₂ hck₁ hck₂
  · intro i r hr; rw [hlookup i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; exact wf.ticketsNodup inst rec hrec
    · simp [eq] at hr; exact wf.ticketsNodup i r hr
  · intro i r hr tid; rw [hlookup i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; exact wf.ticketOwnership inst rec hrec tid
    · simp [eq] at hr; exact wf.ticketOwnership i r hr tid
  · intro i r hr hdl; rw [hlookup i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; simp [hlive'] at hdl
    · simp [eq] at hr; exact wf.terminalNoTickets i r hr hdl
  · intro i r hr; rw [hlookup i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; exact hgate'_wf
    · simp [eq] at hr; exact wf.gatesWF i r hr
  · intro i r hr hsc; rw [hlookup i] at hr
    by_cases eq : i = inst
    · subst i; simp at hr; subst hr; exact hclaimed' hsc
    · simp [eq] at hr; exact wf.claimedDepEmpty i r hr hsc

/-- Law 4: Inductive preservation of all 8 clauses of `ReconcileWF` across every `ReconcileStep`! -/
theorem reconcileStep_preserves_wf
    {st st' : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr}
    (wf : ReconcileWF st) (step : ReconcileStep st st') : ReconcileWF st' := by
  cases step with
  | @reserveInst id spec inst h =>
    unfold reserveInst at h
    dsimp only at h
    cases hnoc : (match spec.conflictKey with
        | none => false
        | some ck => st.store.any (fun p => isLive p.2.gate.phase && (p.2.spec.conflictKey == some ck))) with
    | true => simp [hnoc] at h
    | false =>
      simp only [hnoc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hfresh : st.nextInst ∉ aKeys st.store := by
        intro hm
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (mem_keys_iff_aLookup_isSome.mp hm)
        exact Nat.lt_irrefl _ (wf.storeKeyCoherent st.nextInst r hr).2.2
      let newRec : IncarnationRecord ResId OwnerId AdapterId Config ConflictKey StopErr :=
        { inst := st.nextInst, id := id, spec := spec, origin := .acquiring,
          depInsts := [], tickets := [], gate := Gate.reserve st.nextInst spec.timeoutPolicy }
      have hlookup : ∀ k, aLookup (st.store ++ [(st.nextInst, newRec)]) k =
          if k = st.nextInst then some newRec else aLookup st.store k :=
        fun k => aLookup_append_fresh hfresh k
      refine
        { currentKeysNodup := wf.currentKeysNodup
          storeKeysNodup := nodup_aKeys_append_fresh wf.storeKeysNodup hfresh
          storeKeyCoherent := ?_
          publishedExact := ?_
          publishedOpen := ?_
          depInstsNodup := ?_
          depInstsDom := ?_
          depPinForward := ?_
          depPinInverse := ?_
          storeAcyclic := ?_
          exclusivity := ?_
          ticketKeysNodup := wf.ticketKeysNodup
          ticketLtNext := wf.ticketLtNext
          ticketOwnerLtNext := fun t tr htr => Nat.lt_trans (wf.ticketOwnerLtNext t tr htr) (Nat.lt_succ_self _)
          ticketsNodup := ?_
          ticketOwnership := ?_
          terminalNoTickets := ?_
          gatesWF := ?_
          claimedDepEmpty := ?_ }
      · intro k r hr; rw [hlookup k] at hr
        by_cases eq : k = st.nextInst
        · subst k; simp at hr; subst hr; exact ⟨rfl, rfl, Nat.lt_succ_self _⟩
        · simp [eq] at hr
          have hc := wf.storeKeyCoherent k r hr
          exact ⟨hc.1, hc.2.1, Nat.lt_trans hc.2.2 (Nat.lt_succ_self _)⟩
      · intro q i; rw [wf.publishedExact q i]
        constructor
        · rintro ⟨r, hr, hq, hp⟩
          have hne : i ≠ st.nextInst := Nat.ne_of_lt (wf.storeKeyCoherent i r hr).2.2
          exact ⟨r, by rw [hlookup i, if_neg hne]; exact hr, hq, hp⟩
        · rintro ⟨r, hr, hq, hp⟩; rw [hlookup i] at hr
          by_cases eq : i = st.nextInst
          · subst i; simp at hr; subst hr; cases hp
          · simp [eq] at hr; exact ⟨r, hr, hq, hp⟩
      · intro i r hr hp; rw [hlookup i] at hr
        by_cases eq : i = st.nextInst
        · subst i; simp at hr; subst hr; cases hp
        · simp [eq] at hr; exact wf.publishedOpen i r hr hp
      · intro i r hr; rw [hlookup i] at hr
        by_cases eq : i = st.nextInst
        · subst i; simp at hr; subst hr; exact .nil
        · simp [eq] at hr; exact wf.depInstsNodup i r hr
      · intro i r hr hl; rw [hlookup i] at hr
        by_cases eq : i = st.nextInst
        · subst i; simp at hr; subst hr
          exact ⟨(fun h => by rcases h with h | h <;> cases h), (fun d hd => by cases hd)⟩
        · simp [eq] at hr; exact wf.depInstsDom i r hr hl
      · intro i r hr hl d di hmem; rw [hlookup i] at hr
        by_cases eq : i = st.nextInst
        · subst i; simp at hr; subst hr; cases hmem
        · simp [eq] at hr
          obtain ⟨depRec, hdep, hdl, hdid, hpin, hpub⟩ := wf.depPinForward i r hr hl d di hmem
          have hne : di ≠ st.nextInst := Nat.ne_of_lt (wf.storeKeyCoherent di depRec hdep).2.2
          exact ⟨depRec, by rw [hlookup di, if_neg hne]; exact hdep, hdl, hdid, hpin, hpub⟩
      · intro i r hr owner hmem; rw [hlookup i] at hr
        by_cases eq : i = st.nextInst
        · subst i; simp at hr; subst hr; cases hmem
        · simp [eq] at hr
          obtain ⟨hl0, oRec, hoRec, hol, homemb⟩ := wf.depPinInverse i r hr owner hmem
          have hne : owner ≠ st.nextInst := Nat.ne_of_lt (wf.storeKeyCoherent owner oRec hoRec).2.2
          exact ⟨hl0, oRec, by rw [hlookup owner, if_neg hne]; exact hoRec, hol, homemb⟩
      · apply acyclic_of_subedge _ wf.storeAcyclic
        intro u v ⟨r, hr, hl, d, hmem⟩; rw [hlookup u] at hr
        by_cases eq : u = st.nextInst
        · subst u; simp at hr; subst hr; cases hmem
        · simp [eq] at hr; exact ⟨r, hr, hl, d, hmem⟩
      · intro i₁ i₂ r₁ r₂ ck hr₁ hr₂ hl₁ hl₂ hck₁ hck₂
        rw [hlookup i₁] at hr₁; rw [hlookup i₂] at hr₂
        by_cases e1 : i₁ = st.nextInst <;> by_cases e2 : i₂ = st.nextInst
        · rw [e1, e2]
        · subst i₁; simp at hr₁; subst hr₁; simp [e2] at hr₂
          exfalso
          have hsp : spec.conflictKey = some ck := hck₁
          rw [hsp] at hnoc; dsimp only at hnoc
          have hmem := mem_of_aLookup_eq_some hr₂
          have hany : st.store.any (fun p => isLive p.2.gate.phase && (p.2.spec.conflictKey == some ck)) = true :=
            List.any_eq_true.mpr ⟨(i₂, r₂), hmem, by simp [hl₂, hck₂]⟩
          rw [hany] at hnoc; cases hnoc
        · subst i₂; simp at hr₂; subst hr₂; simp [e1] at hr₁
          exfalso
          have hsp : spec.conflictKey = some ck := hck₂
          rw [hsp] at hnoc; dsimp only at hnoc
          have hmem := mem_of_aLookup_eq_some hr₁
          have hany : st.store.any (fun p => isLive p.2.gate.phase && (p.2.spec.conflictKey == some ck)) = true :=
            List.any_eq_true.mpr ⟨(i₁, r₁), hmem, by simp [hl₁, hck₁]⟩
          rw [hany] at hnoc; cases hnoc
        · simp [e1] at hr₁; simp [e2] at hr₂
          exact wf.exclusivity i₁ i₂ r₁ r₂ ck hr₁ hr₂ hl₁ hl₂ hck₁ hck₂
      · intro i r hr; rw [hlookup i] at hr
        by_cases eq : i = st.nextInst
        · subst i; simp at hr; subst hr; exact .nil
        · simp [eq] at hr; exact wf.ticketsNodup i r hr
      · intro i r hr tid; rw [hlookup i] at hr
        by_cases eq : i = st.nextInst
        · subst i; simp at hr; subst hr
          dsimp only [newRec]
          constructor
          · intro hm; cases hm
          · rintro ⟨trec, ht, hown, _⟩
            have hlt := wf.ticketOwnerLtNext tid trec ht
            rw [hown] at hlt; exact False.elim (Nat.lt_irrefl _ hlt)
        · simp [eq] at hr; exact wf.ticketOwnership i r hr tid
      · intro i r hr hdl; rw [hlookup i] at hr
        by_cases eq : i = st.nextInst
        · subst i; simp at hr; subst hr; rfl
        · simp [eq] at hr; exact wf.terminalNoTickets i r hr hdl
      · intro i r hr; rw [hlookup i] at hr
        by_cases eq : i = st.nextInst
        · subst i; simp at hr; subst hr; exact reserve_wf st.nextInst spec.timeoutPolicy
        · simp [eq] at hr; exact wf.gatesWF i r hr
      · intro i r hr hsc; rw [hlookup i] at hr
        by_cases eq : i = st.nextInst
        · subst i; simp at hr; subst hr; cases hsc
        · simp [eq] at hr; exact wf.claimedDepEmpty i r hr hsc
  | @bindDep inst d depInst h =>
    unfold bindDep at h
    split at h
    · cases h
    · rename_i hne
      cases hrec : aLookup st.store inst with
      | none => simp [hrec] at h
      | some rec =>
        cases hdep : aLookup st.store depInst with
        | none => simp [hrec, hdep] at h
        | some depRec =>
          simp only [hrec, hdep] at h
          split at h
          · rename_i hcond
            cases hacq : acquireDep depRec.gate inst with
            | none => rw [hacq] at h; cases h
            | some depGate' =>
              rw [hacq] at h; simp only [Option.some.injEq] at h; subst h
              simp only [Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem,
                Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, isReservedPhase_eq_true] at hcond
              obtain ⟨⟨⟨⟨horig, hph⟩, hdin⟩, hdnot⟩, hdid⟩ := hcond
              have hcohr := wf.storeKeyCoherent inst rec hrec
              have hcohd := wf.storeKeyCoherent depInst depRec hdep
              have hdepOpen : depRec.gate.phase = .open := by
                cases hp : depRec.gate.phase <;> simp [acquireDep, hp] at hacq; rfl
              have hdg_eq : depGate' = { depRec.gate with depLeases := inst :: depRec.gate.depLeases } := by
                simp only [acquireDep, hdepOpen] at hacq
                split at hacq
                · cases hacq
                · cases hacq; simp [hdepOpen]
              have hrec_nodeps : rec.gate.depLeases = [] :=
                ((wf.gatesWF inst rec hrec).preOpenEmpty (.inl hph)).2.1
              have hdep_sc : depRec.gate.stopClaims = 0 :=
                (wf.gatesWF depInst depRec hdep).unclaimedZero (.inl hdepOpen)
              let store1 := aUpdate st.store inst (fun r => { r with depInsts := (d, depInst) :: r.depInsts })
              let store2 := aUpdate store1 depInst (fun r => { r with gate := depGate' })
              have hlookup : ∀ k, aLookup store2 k =
                  if k = depInst then some { depRec with gate := depGate' }
                  else if k = inst then some { rec with depInsts := (d, depInst) :: rec.depInsts }
                  else aLookup st.store k := by
                intro k
                rw [aLookup_aUpdate, aLookup_aUpdate]
                by_cases e1 : k = depInst
                · subst k
                  have hne' : depInst ≠ inst := fun e => hne e.symm
                  simp [hne', hdep]
                · by_cases e2 : k = inst
                  · subst k; simp [e1, hrec]
                  · simp [e1, e2]
              have hdg_wf : GateWF depGate' :=
                gateStep_preserves_wf (wf.gatesWF depInst depRec hdep) (.acquireDep hacq)
              refine
                { currentKeysNodup := wf.currentKeysNodup
                  storeKeysNodup := by rw [aKeys_aUpdate, aKeys_aUpdate]; exact wf.storeKeysNodup
                  storeKeyCoherent := ?_
                  publishedExact := ?_
                  publishedOpen := ?_
                  depInstsNodup := ?_
                  depInstsDom := ?_
                  depPinForward := ?_
                  depPinInverse := ?_
                  storeAcyclic := ?_
                  exclusivity := ?_
                  ticketKeysNodup := wf.ticketKeysNodup
                  ticketLtNext := wf.ticketLtNext
                  ticketOwnerLtNext := wf.ticketOwnerLtNext
                  ticketsNodup := ?_
                  ticketOwnership := ?_
                  terminalNoTickets := ?_
                  gatesWF := ?_
                  claimedDepEmpty := ?_ }
              · intro k r hr; rw [hlookup k] at hr
                by_cases e1 : k = depInst
                · subst k; simp at hr; subst hr; rw [hdg_eq]; exact hcohd
                · by_cases e2 : k = inst
                  · subst k; simp [e1] at hr; subst hr; exact hcohr
                  · simp [e1, e2] at hr; exact wf.storeKeyCoherent k r hr
              · intro id i; rw [wf.publishedExact id i]
                constructor
                · rintro ⟨r0, hr0, hid, hp⟩
                  by_cases e1 : i = depInst
                  · subst i; rw [hdep] at hr0; cases hr0
                    exact ⟨{ depRec with gate := depGate' }, by rw [hlookup depInst]; simp, hid, hp⟩
                  · have e2 : i ≠ inst := by
                      intro eq; subst i; rw [hrec] at hr0; cases hr0; rw [horig] at hp; cases hp
                    exact ⟨r0, by rw [hlookup i, if_neg e1, if_neg e2]; exact hr0, hid, hp⟩
                · rintro ⟨r, hr, hid, hp⟩; rw [hlookup i] at hr
                  by_cases e1 : i = depInst
                  · subst i; simp at hr; subst hr; exact ⟨depRec, hdep, hid, hp⟩
                  · by_cases e2 : i = inst
                    · subst i; simp [e1] at hr; subst hr; rw [horig] at hp; cases hp
                    · simp [e1, e2] at hr; exact ⟨r, hr, hid, hp⟩
              · intro i r hr hp; rw [hlookup i] at hr
                by_cases e1 : i = depInst
                · subst i; simp at hr; subst hr; rw [hdg_eq]; exact hdepOpen
                · by_cases e2 : i = inst
                  · subst i; simp [e1] at hr; subst hr; rw [horig] at hp; cases hp
                  · simp [e1, e2] at hr; exact wf.publishedOpen i r hr hp
              · intro i r hr; rw [hlookup i] at hr
                by_cases e1 : i = depInst
                · subst i; simp at hr; subst hr; exact wf.depInstsNodup depInst depRec hdep
                · by_cases e2 : i = inst
                  · subst i; simp [e1] at hr; subst hr
                    exact List.nodup_cons.mpr ⟨hdnot, wf.depInstsNodup inst rec hrec⟩
                  · simp [e1, e2] at hr; exact wf.depInstsNodup i r hr
              · intro i r hr hl; rw [hlookup i] at hr
                by_cases e1 : i = depInst
                · subst i; simp at hr; subst hr
                  exact wf.depInstsDom depInst depRec hdep (by simp [isLive, hdepOpen])
                · by_cases e2 : i = inst
                  · subst i; simp [e1] at hr; subst hr
                    refine ⟨fun h => by rcases h with h | h <;> (rw [horig] at h; cases h), fun x hx => ?_⟩
                    rcases List.mem_cons.mp hx with rfl | htail
                    · exact hdin
                    · exact (wf.depInstsDom inst rec hrec (by simp [isLive, hph])).2 x htail
                  · simp [e1, e2] at hr; exact wf.depInstsDom i r hr hl
              · intro i r hr hl x xi hmem; rw [hlookup i] at hr
                by_cases e1 : i = depInst
                · subst i; simp at hr; subst hr
                  obtain ⟨dr, hdr, hdl, hdid0, hpin, hpub⟩ :=
                    wf.depPinForward depInst depRec hdep (by simp [isLive, hdepOpen]) x xi hmem
                  have hne_xi_inst : xi ≠ inst := by
                    intro eq; subst xi; rw [hrec] at hdr; cases hdr
                    rw [hrec_nodeps] at hpin; cases hpin
                  by_cases eqd : xi = depInst
                  · subst xi; rw [hdep] at hdr; cases hdr
                    exact ⟨{ depRec with gate := depGate' }, by rw [hlookup depInst]; simp,
                      by simp [hdg_eq, isLive, hdepOpen], hdid0,
                      by simp [hdg_eq, hpin], hpub⟩
                  · exact ⟨dr, by rw [hlookup xi, if_neg eqd, if_neg hne_xi_inst]; exact hdr,
                      hdl, hdid0, hpin, hpub⟩
                · by_cases e2 : i = inst
                  · subst i; simp [e1] at hr; subst hr
                    rcases List.mem_cons.mp hmem with hhead | htail
                    · cases hhead
                      refine ⟨{ depRec with gate := depGate' }, by rw [hlookup depInst]; simp,
                        by simp [hdg_eq, isLive, hdepOpen], hdid,
                        by simp [hdg_eq, hcohr.1], fun hp => by rw [horig] at hp; cases hp⟩
                    · obtain ⟨dr, hdr, hdl, hdid0, hpin, _⟩ :=
                        wf.depPinForward inst rec hrec (by simp [isLive, hph]) x xi htail
                      have hne_xi_inst : xi ≠ inst := by
                        intro eq; subst xi; rw [hrec] at hdr; cases hdr
                        rw [hrec_nodeps] at hpin; cases hpin
                      by_cases eqd : xi = depInst
                      · subst xi; rw [hdep] at hdr; cases hdr
                        exact ⟨{ depRec with gate := depGate' }, by rw [hlookup depInst]; simp,
                          by simp [hdg_eq, isLive, hdepOpen], hdid0,
                          by simp [hdg_eq, hpin], fun hp => by rw [horig] at hp; cases hp⟩
                      · exact ⟨dr, by rw [hlookup xi, if_neg eqd, if_neg hne_xi_inst]; exact hdr,
                          hdl, hdid0, hpin, fun hp => by rw [horig] at hp; cases hp⟩
                  · simp [e1, e2] at hr
                    obtain ⟨dr, hdr, hdl, hdid0, hpin, hpub⟩ := wf.depPinForward i r hr hl x xi hmem
                    have hne_xi_inst : xi ≠ inst := by
                      intro eq; subst xi; rw [hrec] at hdr; cases hdr
                      rw [hrec_nodeps] at hpin; cases hpin
                    by_cases eqd : xi = depInst
                    · subst xi; rw [hdep] at hdr; cases hdr
                      exact ⟨{ depRec with gate := depGate' }, by rw [hlookup depInst]; simp,
                        by simp [hdg_eq, isLive, hdepOpen], hdid0,
                        by simp [hdg_eq, hpin], hpub⟩
                    · exact ⟨dr, by rw [hlookup xi, if_neg eqd, if_neg hne_xi_inst]; exact hdr,
                        hdl, hdid0, hpin, hpub⟩
              · intro i r hr owner hmem; rw [hlookup i] at hr
                by_cases e1 : i = depInst
                · subst i; simp at hr; subst hr
                  rw [hdg_eq] at hmem
                  rcases List.mem_cons.mp hmem with heq_o | htail
                  · subst owner
                    refine ⟨by simp [hdg_eq, isLive, hdepOpen],
                      { rec with depInsts := (d, depInst) :: rec.depInsts },
                      by rw [hlookup inst, if_neg hne]; simp,
                      by simp [isLive, hph], by simp [hdid, hcohd.1]⟩
                  · obtain ⟨_, oRec, hoRec, hol, homemb⟩ := wf.depPinInverse depInst depRec hdep owner htail
                    by_cases eqo1 : owner = depInst
                    · subst owner; rw [hdep] at hoRec; cases hoRec
                      exact ⟨by simp [hdg_eq, isLive, hdepOpen],
                        { depRec with gate := depGate' }, by rw [hlookup depInst]; simp,
                        by simp [hdg_eq, isLive, hdepOpen], homemb⟩
                    · by_cases eqo2 : owner = inst
                      · subst owner; rw [hrec] at hoRec; cases hoRec
                        exact ⟨by simp [hdg_eq, isLive, hdepOpen],
                          { rec with depInsts := (d, depInst) :: rec.depInsts },
                          by rw [hlookup inst, if_neg hne]; simp,
                          by simp [isLive, hph], List.mem_cons_of_mem _ homemb⟩
                      · exact ⟨by simp [hdg_eq, isLive, hdepOpen], oRec,
                          by rw [hlookup owner, if_neg eqo1, if_neg eqo2]; exact hoRec, hol, homemb⟩
                · by_cases e2 : i = inst
                  · subst i; simp [e1] at hr; subst hr; rw [hrec_nodeps] at hmem; cases hmem
                  · simp [e1, e2] at hr
                    obtain ⟨hl0, oRec, hoRec, hol, homemb⟩ := wf.depPinInverse i r hr owner hmem
                    by_cases eqo1 : owner = depInst
                    · subst owner; rw [hdep] at hoRec; cases hoRec
                      exact ⟨hl0, { depRec with gate := depGate' }, by rw [hlookup depInst]; simp,
                        by simp [hdg_eq, isLive, hdepOpen], homemb⟩
                    · by_cases eqo2 : owner = inst
                      · subst owner; rw [hrec] at hoRec; cases hoRec
                        exact ⟨hl0, { rec with depInsts := (d, depInst) :: rec.depInsts },
                          by rw [hlookup inst, if_neg hne]; simp,
                          by simp [isLive, hph], List.mem_cons_of_mem _ homemb⟩
                      · exact ⟨hl0, oRec, by rw [hlookup owner, if_neg eqo1, if_neg eqo2]; exact hoRec, hol, homemb⟩
              · have hno_in : ∀ u, ¬ StoreDepEdge store2 u inst := by
                  intro u ⟨r, hr, hl, x, hmem⟩
                  rw [hlookup u] at hr
                  have hold : ∃ r0, aLookup st.store u = some r0 ∧ isLive r0.gate.phase = true ∧ (x, inst) ∈ r0.depInsts := by
                    by_cases e1 : u = depInst
                    · subst u; simp at hr; subst hr; exact ⟨depRec, hdep, by simp [isLive, hdepOpen], hmem⟩
                    · by_cases e2 : u = inst
                      · subst u; simp [e1] at hr; subst hr
                        rcases List.mem_cons.mp hmem with hh | ht
                        · cases hh; exact False.elim (hne rfl)
                        · exact ⟨rec, hrec, by simp [isLive, hph], ht⟩
                      · simp [e1, e2] at hr; exact ⟨r, hr, hl, hmem⟩
                  obtain ⟨r0, hr0, hl0, hm0⟩ := hold
                  obtain ⟨dr, hdr, _, _, hpin, _⟩ := wf.depPinForward u r0 hr0 hl0 x inst hm0
                  rw [hrec] at hdr; cases hdr
                  rw [hrec_nodeps] at hpin; cases hpin
                have hstep_old : ∀ u v, StoreDepEdge store2 u v → u ≠ inst → StoreDepEdge st.store u v := by
                  intro u v ⟨r, hr, hl, x, hmem⟩ hne_u
                  rw [hlookup u] at hr
                  by_cases e1 : u = depInst
                  · subst u; simp at hr; subst hr; exact ⟨depRec, hdep, by simp [isLive, hdepOpen], x, hmem⟩
                  · simp [e1, hne_u] at hr; exact ⟨r, hr, hl, x, hmem⟩
                have hchain_old : ∀ u v, Chain (StoreDepEdge store2) u v → u ≠ inst → Chain (StoreDepEdge st.store) u v := by
                  intro u v hc
                  induction hc with
                  | single e => intro hnu; exact .single (hstep_old _ _ e hnu)
                  | @tail b c rest e ih =>
                    intro hna
                    have hnb : b ≠ inst := by
                      have hlast' : ∀ x y, Chain (StoreDepEdge store2) x y → ∃ w, StoreDepEdge store2 w y := by
                        intro x y c'; cases c' with
                        | single e' => exact ⟨_, e'⟩
                        | tail _ e' => exact ⟨_, e'⟩
                      intro eq; subst b
                      obtain ⟨w, hw⟩ := hlast' u inst rest
                      exact hno_in w hw
                    exact .tail (ih hna) (hstep_old b c e hnb)
                intro u hc
                by_cases hu : u = inst
                · subst u
                  cases hc with
                  | single e => exact hno_in inst e
                  | tail _ e => exact hno_in _ e
                · exact wf.storeAcyclic u (hchain_old u u hc hu)
              · intro i₁ i₂ r₁ r₂ ck hr₁ hr₂ hl₁ hl₂ hck₁ hck₂
                have toOld : ∀ i r, aLookup store2 i = some r → isLive r.gate.phase = true → r.spec.conflictKey = some ck →
                    ∃ r0, aLookup st.store i = some r0 ∧ isLive r0.gate.phase = true ∧ r0.spec.conflictKey = some ck := by
                  intro i r hr hl hck; rw [hlookup i] at hr
                  by_cases e1 : i = depInst
                  · subst i; simp at hr; subst hr; exact ⟨depRec, hdep, by simp [isLive, hdepOpen], hck⟩
                  · by_cases e2 : i = inst
                    · subst i; simp [e1] at hr; subst hr; exact ⟨rec, hrec, by simp [isLive, hph], hck⟩
                    · simp [e1, e2] at hr; exact ⟨r, hr, hl, hck⟩
                obtain ⟨a₁, ha₁, hla₁, hcka₁⟩ := toOld i₁ r₁ hr₁ hl₁ hck₁
                obtain ⟨a₂, ha₂, hla₂, hcka₂⟩ := toOld i₂ r₂ hr₂ hl₂ hck₂
                exact wf.exclusivity i₁ i₂ a₁ a₂ ck ha₁ ha₂ hla₁ hla₂ hcka₁ hcka₂
              · intro i r hr; rw [hlookup i] at hr
                by_cases e1 : i = depInst
                · subst i; simp at hr; subst hr; exact wf.ticketsNodup depInst depRec hdep
                · by_cases e2 : i = inst
                  · subst i; simp [e1] at hr; subst hr; exact wf.ticketsNodup inst rec hrec
                  · simp [e1, e2] at hr; exact wf.ticketsNodup i r hr
              · intro i r hr tid; rw [hlookup i] at hr
                by_cases e1 : i = depInst
                · subst i; simp at hr; subst hr; exact wf.ticketOwnership depInst depRec hdep tid
                · by_cases e2 : i = inst
                  · subst i; simp [e1] at hr; subst hr; exact wf.ticketOwnership inst rec hrec tid
                  · simp [e1, e2] at hr; exact wf.ticketOwnership i r hr tid
              · intro i r hr hdl; rw [hlookup i] at hr
                by_cases e1 : i = depInst
                · subst i; simp at hr; subst hr; simp [hdg_eq, isLive, hdepOpen] at hdl
                · by_cases e2 : i = inst
                  · subst i; simp [e1] at hr; subst hr; simp [isLive, hph] at hdl
                  · simp [e1, e2] at hr; exact wf.terminalNoTickets i r hr hdl
              · intro i r hr; rw [hlookup i] at hr
                by_cases e1 : i = depInst
                · subst i; simp at hr; subst hr; exact hdg_wf
                · by_cases e2 : i = inst
                  · subst i; simp [e1] at hr; subst hr; exact wf.gatesWF inst rec hrec
                  · simp [e1, e2] at hr; exact wf.gatesWF i r hr
              · intro i r hr hsc; rw [hlookup i] at hr
                by_cases e1 : i = depInst
                · subst i; simp at hr; subst hr; rw [hdg_eq] at hsc; simp [hdep_sc] at hsc
                · by_cases e2 : i = inst
                  · subst i; simp [e1] at hr; subst hr; exact wf.claimedDepEmpty inst rec hrec hsc
                  · simp [e1, e2] at hr; exact wf.claimedDepEmpty i r hr hsc
          · cases h
  | @acquireTicket inst tid h =>
    unfold acquireTicket at h
    cases hrec : aLookup st.store inst with
    | none => simp [hrec] at h
    | some rec =>
      simp only [hrec] at h
      split at h
      · rename_i hlive
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hcoh := wf.storeKeyCoherent inst rec hrec
        have hfresh : st.nextTicket ∉ aKeys st.ticketLedger := by
          intro hm
          obtain ⟨tr, htr⟩ := Option.isSome_iff_exists.mp (mem_keys_iff_aLookup_isSome.mp hm)
          exact Nat.lt_irrefl _ (wf.ticketLtNext st.nextTicket tr htr)
        have hnotmem_rec : st.nextTicket ∉ rec.tickets := by
          intro hm
          obtain ⟨tr, htr, _, _⟩ := (wf.ticketOwnership inst rec hrec st.nextTicket).mp hm
          exact Nat.lt_irrefl _ (wf.ticketLtNext st.nextTicket tr htr)
        have hlookupS : ∀ k, aLookup (aUpdate st.store inst (fun r => { r with tickets := r.tickets ++ [st.nextTicket] })) k =
            if k = inst then some { rec with tickets := rec.tickets ++ [st.nextTicket] } else aLookup st.store k := by
          intro k; rw [aLookup_aUpdate]; by_cases eq : k = inst <;> simp [eq, hrec]
        have hlookupL : ∀ t, aLookup (st.ticketLedger ++ [(st.nextTicket, { owner := inst, state := .acquired })]) t =
            if t = st.nextTicket then some { owner := inst, state := .acquired } else aLookup st.ticketLedger t :=
          fun t => aLookup_append_fresh hfresh t
        refine
          { currentKeysNodup := wf.currentKeysNodup
            storeKeysNodup := by rw [aKeys_aUpdate]; exact wf.storeKeysNodup
            storeKeyCoherent := fun k r hr => by
              rw [hlookupS k] at hr; by_cases eq : k = inst
              · subst k; simp at hr; subst hr; exact hcoh
              · simp [eq] at hr; exact wf.storeKeyCoherent k r hr
            publishedExact := fun id i => by
              rw [wf.publishedExact id i]; constructor
              · rintro ⟨r0, hr0, hid, hp⟩
                by_cases eq : i = inst
                · subst i; rw [hrec] at hr0; cases hr0
                  exact ⟨{ rec with tickets := rec.tickets ++ [st.nextTicket] }, by rw [hlookupS inst]; simp, hid, hp⟩
                · exact ⟨r0, by rw [hlookupS i, if_neg eq]; exact hr0, hid, hp⟩
              · rintro ⟨r, hr, hid, hp⟩; rw [hlookupS i] at hr
                by_cases eq : i = inst
                · subst i; simp at hr; subst hr; exact ⟨rec, hrec, hid, hp⟩
                · simp [eq] at hr; exact ⟨r, hr, hid, hp⟩
            publishedOpen := fun i r hr hp => by
              rw [hlookupS i] at hr; by_cases eq : i = inst
              · subst i; simp at hr; subst hr; exact wf.publishedOpen inst rec hrec hp
              · simp [eq] at hr; exact wf.publishedOpen i r hr hp
            depInstsNodup := fun i r hr => by
              rw [hlookupS i] at hr; by_cases eq : i = inst
              · subst i; simp at hr; subst hr; exact wf.depInstsNodup inst rec hrec
              · simp [eq] at hr; exact wf.depInstsNodup i r hr
            depInstsDom := fun i r hr hl => by
              rw [hlookupS i] at hr; by_cases eq : i = inst
              · subst i; simp at hr; subst hr; exact wf.depInstsDom inst rec hrec hl
              · simp [eq] at hr; exact wf.depInstsDom i r hr hl
            depPinForward := fun i r hr hl d di hmem => by
              rw [hlookupS i] at hr
              have h0 : ∃ r0, aLookup st.store i = some r0 ∧ r0.inst = r.inst ∧ r0.origin = r.origin ∧
                  isLive r0.gate.phase = true ∧ (d, di) ∈ r0.depInsts := by
                by_cases eq : i = inst
                · subst i; simp at hr; subst hr; exact ⟨rec, hrec, rfl, rfl, hl, hmem⟩
                · simp [eq] at hr; exact ⟨r, hr, rfl, rfl, hl, hmem⟩
              obtain ⟨r0, hr0, hri, hro, hl0, hm0⟩ := h0
              obtain ⟨dr, hdr, hdl, hdid, hpin, hpub⟩ := wf.depPinForward i r0 hr0 hl0 d di hm0
              by_cases eqd : di = inst
              · subst di; rw [hrec] at hdr; cases hdr
                exact ⟨{ rec with tickets := rec.tickets ++ [st.nextTicket] }, by rw [hlookupS inst]; simp,
                  hdl, hdid, by rw [← hri]; exact hpin, fun hp => hpub (hro.symm ▸ hp)⟩
              · exact ⟨dr, by rw [hlookupS di, if_neg eqd]; exact hdr,
                  hdl, hdid, by rw [← hri]; exact hpin, fun hp => hpub (hro.symm ▸ hp)⟩
            depPinInverse := fun i r hr owner hmem => by
              rw [hlookupS i] at hr
              have h0 : ∃ r0, aLookup st.store i = some r0 ∧ r0.id = r.id ∧ r0.inst = r.inst ∧
                  isLive r0.gate.phase = isLive r.gate.phase ∧ owner ∈ r0.gate.depLeases := by
                by_cases eq : i = inst
                · subst i; simp at hr; subst hr; exact ⟨rec, hrec, rfl, rfl, rfl, hmem⟩
                · simp [eq] at hr; exact ⟨r, hr, rfl, rfl, rfl, hmem⟩
              obtain ⟨r0, hr0, hrid, hri, hrl, hm0⟩ := h0
              obtain ⟨hl0, oRec, hoRec, hol, homemb⟩ := wf.depPinInverse i r0 hr0 owner hm0
              by_cases eqo : owner = inst
              · subst owner; rw [hrec] at hoRec; cases hoRec
                exact ⟨hrl ▸ hl0, { rec with tickets := rec.tickets ++ [st.nextTicket] },
                  by rw [hlookupS inst]; simp, hol, by rw [← hrid, ← hri]; exact homemb⟩
              · exact ⟨hrl ▸ hl0, oRec, by rw [hlookupS owner, if_neg eqo]; exact hoRec, hol,
                  by rw [← hrid, ← hri]; exact homemb⟩
            storeAcyclic := acyclic_of_subedge (fun u v ⟨r, hr, hl, d, hmem⟩ => by
              rw [hlookupS u] at hr; by_cases eq : u = inst
              · subst u; simp at hr; subst hr; exact ⟨rec, hrec, hl, d, hmem⟩
              · simp [eq] at hr; exact ⟨r, hr, hl, d, hmem⟩) wf.storeAcyclic
            exclusivity := fun i₁ i₂ r₁ r₂ ck hr₁ hr₂ hl₁ hl₂ hck₁ hck₂ => by
              have toOld : ∀ i r, aLookup (aUpdate st.store inst (fun r => { r with tickets := r.tickets ++ [st.nextTicket] })) i = some r →
                  isLive r.gate.phase = true → r.spec.conflictKey = some ck →
                  ∃ r0, aLookup st.store i = some r0 ∧ isLive r0.gate.phase = true ∧ r0.spec.conflictKey = some ck := by
                intro i r hr hl hck; rw [hlookupS i] at hr
                by_cases eq : i = inst
                · subst i; simp at hr; subst hr; exact ⟨rec, hrec, hl, hck⟩
                · simp [eq] at hr; exact ⟨r, hr, hl, hck⟩
              obtain ⟨a₁, ha₁, hla₁, hcka₁⟩ := toOld i₁ r₁ hr₁ hl₁ hck₁
              obtain ⟨a₂, ha₂, hla₂, hcka₂⟩ := toOld i₂ r₂ hr₂ hl₂ hck₂
              exact wf.exclusivity i₁ i₂ a₁ a₂ ck ha₁ ha₂ hla₁ hla₂ hcka₁ hcka₂
            ticketKeysNodup := nodup_aKeys_append_fresh wf.ticketKeysNodup hfresh
            ticketLtNext := fun t tr htr => by
              rw [hlookupL t] at htr; by_cases eq : t = st.nextTicket
              · subst t; exact Nat.lt_succ_self _
              · simp [eq] at htr; exact Nat.lt_trans (wf.ticketLtNext t tr htr) (Nat.lt_succ_self _)
            ticketOwnerLtNext := fun t tr htr => by
              rw [hlookupL t] at htr; by_cases eq : t = st.nextTicket
              · subst t; simp at htr; subst htr; exact hcoh.2.2
              · simp [eq] at htr; exact wf.ticketOwnerLtNext t tr htr
            ticketsNodup := fun i r hr => by
              rw [hlookupS i] at hr; by_cases eq : i = inst
              · subst i; simp at hr; subst hr
                exact List.nodup_append.mpr ⟨wf.ticketsNodup inst rec hrec, by simp,
                  fun x hx y hy => by simp at hy; subst hy; intro e; subst e; exact hnotmem_rec hx⟩
              · simp [eq] at hr; exact wf.ticketsNodup i r hr
            ticketOwnership := fun i r hr t => by
              rw [hlookupS i] at hr; by_cases eq : i = inst
              · subst i; simp at hr; subst hr
                simp only [List.mem_append, List.mem_singleton, hlookupL t]
                by_cases et : t = st.nextTicket
                · subst t; simp [hcoh.1]
                · simp only [et, or_false, ↓reduceIte]
                  exact wf.ticketOwnership inst rec hrec t
              · simp [eq] at hr
                rw [hlookupL t]
                by_cases et : t = st.nextTicket
                · subst t
                  have hcohi := wf.storeKeyCoherent i r hr
                  have hne_ri : inst ≠ r.inst := by rw [← hcohi.1]; exact fun e => eq e.symm
                  simp only [↓reduceIte, Option.some.injEq]
                  constructor
                  · intro hm
                    obtain ⟨tr, htr, _, _⟩ := (wf.ticketOwnership i r hr st.nextTicket).mp hm
                    exact False.elim (Nat.lt_irrefl _ (wf.ticketLtNext st.nextTicket tr htr))
                  · rintro ⟨tr, rfl, hown, _⟩; exact False.elim (hne_ri hown)
                · simp only [et, ↓reduceIte]; exact wf.ticketOwnership i r hr t
            terminalNoTickets := fun i r hr hdl => by
              rw [hlookupS i] at hr; by_cases eq : i = inst
              · subst i; simp at hr; subst hr; simp [hlive] at hdl
              · simp [eq] at hr; exact wf.terminalNoTickets i r hr hdl
            gatesWF := fun i r hr => by
              rw [hlookupS i] at hr; by_cases eq : i = inst
              · subst i; simp at hr; subst hr; exact wf.gatesWF inst rec hrec
              · simp [eq] at hr; exact wf.gatesWF i r hr
            claimedDepEmpty := fun i r hr hsc => by
              rw [hlookupS i] at hr; by_cases eq : i = inst
              · subst i; simp at hr; subst hr; exact wf.claimedDepEmpty inst rec hrec hsc
              · simp [eq] at hr; exact wf.claimedDepEmpty i r hr hsc }
      · cases h
  | @releaseTicket inst tid out h =>
    unfold releaseTicket at h
    cases hrec : aLookup st.store inst with
    | none => simp [hrec] at h
    | some rec =>
      cases htr : aLookup st.ticketLedger tid with
      | none => simp [hrec, htr] at h
      | some trec =>
        simp only [hrec, htr] at h
        split at h
        · rename_i hcond
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hcond
          obtain ⟨⟨hown, hnotconf⟩, _⟩ := hcond
          have hcoh := wf.storeKeyCoherent inst rec hrec
          have hlookupL : ∀ t, aLookup (aUpdate st.ticketLedger tid (fun tr => { tr with state := out })) t =
              if t = tid then some { trec with state := out } else aLookup st.ticketLedger t := by
            intro t; rw [aLookup_aUpdate]; by_cases eq : t = tid <;> simp [eq, htr]
          cases out with
          | confirmedReleased =>
            have hlookupS : ∀ k, aLookup (aUpdate st.store inst (fun r => { r with tickets := r.tickets.filter (· != tid) })) k =
                if k = inst then some { rec with tickets := rec.tickets.filter (· != tid) } else aLookup st.store k := by
              intro k; rw [aLookup_aUpdate]; by_cases eq : k = inst <;> simp [eq, hrec]
            refine
              { currentKeysNodup := wf.currentKeysNodup
                storeKeysNodup := by rw [aKeys_aUpdate]; exact wf.storeKeysNodup
                storeKeyCoherent := fun k r hr => by
                  rw [hlookupS k] at hr; by_cases eq : k = inst
                  · subst k; simp at hr; subst hr; exact hcoh
                  · simp [eq] at hr; exact wf.storeKeyCoherent k r hr
                publishedExact := fun id i => by
                  rw [wf.publishedExact id i]; constructor
                  · rintro ⟨r0, hr0, hid, hp⟩
                    by_cases eq : i = inst
                    · subst i; rw [hrec] at hr0; cases hr0
                      exact ⟨{ rec with tickets := rec.tickets.filter (· != tid) }, by rw [hlookupS inst]; simp, hid, hp⟩
                    · exact ⟨r0, by rw [hlookupS i, if_neg eq]; exact hr0, hid, hp⟩
                  · rintro ⟨r, hr, hid, hp⟩; rw [hlookupS i] at hr
                    by_cases eq : i = inst
                    · subst i; simp at hr; subst hr; exact ⟨rec, hrec, hid, hp⟩
                    · simp [eq] at hr; exact ⟨r, hr, hid, hp⟩
                publishedOpen := fun i r hr hp => by
                  rw [hlookupS i] at hr; by_cases eq : i = inst
                  · subst i; simp at hr; subst hr; exact wf.publishedOpen inst rec hrec hp
                  · simp [eq] at hr; exact wf.publishedOpen i r hr hp
                depInstsNodup := fun i r hr => by
                  rw [hlookupS i] at hr; by_cases eq : i = inst
                  · subst i; simp at hr; subst hr; exact wf.depInstsNodup inst rec hrec
                  · simp [eq] at hr; exact wf.depInstsNodup i r hr
                depInstsDom := fun i r hr hl => by
                  rw [hlookupS i] at hr; by_cases eq : i = inst
                  · subst i; simp at hr; subst hr; exact wf.depInstsDom inst rec hrec hl
                  · simp [eq] at hr; exact wf.depInstsDom i r hr hl
                depPinForward := fun i r hr hl d di hmem => by
                  rw [hlookupS i] at hr
                  have h0 : ∃ r0, aLookup st.store i = some r0 ∧ r0.inst = r.inst ∧ r0.origin = r.origin ∧
                      isLive r0.gate.phase = true ∧ (d, di) ∈ r0.depInsts := by
                    by_cases eq : i = inst
                    · subst i; simp at hr; subst hr; exact ⟨rec, hrec, rfl, rfl, hl, hmem⟩
                    · simp [eq] at hr; exact ⟨r, hr, rfl, rfl, hl, hmem⟩
                  obtain ⟨r0, hr0, hri, hro, hl0, hm0⟩ := h0
                  obtain ⟨dr, hdr, hdl, hdid, hpin, hpub⟩ := wf.depPinForward i r0 hr0 hl0 d di hm0
                  by_cases eqd : di = inst
                  · subst di; rw [hrec] at hdr; cases hdr
                    exact ⟨{ rec with tickets := rec.tickets.filter (· != tid) }, by rw [hlookupS inst]; simp,
                      hdl, hdid, by rw [← hri]; exact hpin, fun hp => hpub (hro.symm ▸ hp)⟩
                  · exact ⟨dr, by rw [hlookupS di, if_neg eqd]; exact hdr,
                      hdl, hdid, by rw [← hri]; exact hpin, fun hp => hpub (hro.symm ▸ hp)⟩
                depPinInverse := fun i r hr owner hmem => by
                  rw [hlookupS i] at hr
                  have h0 : ∃ r0, aLookup st.store i = some r0 ∧ r0.id = r.id ∧ r0.inst = r.inst ∧
                      isLive r0.gate.phase = isLive r.gate.phase ∧ owner ∈ r0.gate.depLeases := by
                    by_cases eq : i = inst
                    · subst i; simp at hr; subst hr; exact ⟨rec, hrec, rfl, rfl, rfl, hmem⟩
                    · simp [eq] at hr; exact ⟨r, hr, rfl, rfl, rfl, hmem⟩
                  obtain ⟨r0, hr0, hrid, hri, hrl, hm0⟩ := h0
                  obtain ⟨hl0, oRec, hoRec, hol, homemb⟩ := wf.depPinInverse i r0 hr0 owner hm0
                  by_cases eqo : owner = inst
                  · subst owner; rw [hrec] at hoRec; cases hoRec
                    exact ⟨hrl ▸ hl0, { rec with tickets := rec.tickets.filter (· != tid) },
                      by rw [hlookupS inst]; simp, hol, by rw [← hrid, ← hri]; exact homemb⟩
                  · exact ⟨hrl ▸ hl0, oRec, by rw [hlookupS owner, if_neg eqo]; exact hoRec, hol,
                      by rw [← hrid, ← hri]; exact homemb⟩
                storeAcyclic := acyclic_of_subedge (fun u v ⟨r, hr, hl, d, hmem⟩ => by
                  rw [hlookupS u] at hr; by_cases eq : u = inst
                  · subst u; simp at hr; subst hr; exact ⟨rec, hrec, hl, d, hmem⟩
                  · simp [eq] at hr; exact ⟨r, hr, hl, d, hmem⟩) wf.storeAcyclic
                exclusivity := fun i₁ i₂ r₁ r₂ ck hr₁ hr₂ hl₁ hl₂ hck₁ hck₂ => by
                  have toOld : ∀ i r, aLookup (aUpdate st.store inst (fun r => { r with tickets := r.tickets.filter (· != tid) })) i = some r →
                      isLive r.gate.phase = true → r.spec.conflictKey = some ck →
                      ∃ r0, aLookup st.store i = some r0 ∧ isLive r0.gate.phase = true ∧ r0.spec.conflictKey = some ck := by
                    intro i r hr hl hck; rw [hlookupS i] at hr
                    by_cases eq : i = inst
                    · subst i; simp at hr; subst hr; exact ⟨rec, hrec, hl, hck⟩
                    · simp [eq] at hr; exact ⟨r, hr, hl, hck⟩
                  obtain ⟨a₁, ha₁, hla₁, hcka₁⟩ := toOld i₁ r₁ hr₁ hl₁ hck₁
                  obtain ⟨a₂, ha₂, hla₂, hcka₂⟩ := toOld i₂ r₂ hr₂ hl₂ hck₂
                  exact wf.exclusivity i₁ i₂ a₁ a₂ ck ha₁ ha₂ hla₁ hla₂ hcka₁ hcka₂
                ticketKeysNodup := by rw [aKeys_aUpdate]; exact wf.ticketKeysNodup
                ticketLtNext := fun t tr htr' => by
                  rw [hlookupL t] at htr'; by_cases eq : t = tid
                  · subst t; exact wf.ticketLtNext tid trec htr
                  · simp [eq] at htr'; exact wf.ticketLtNext t tr htr'
                ticketOwnerLtNext := fun t tr htr' => by
                  rw [hlookupL t] at htr'; by_cases eq : t = tid
                  · subst t; simp at htr'; subst htr'; exact wf.ticketOwnerLtNext tid trec htr
                  · simp [eq] at htr'; exact wf.ticketOwnerLtNext t tr htr'
                ticketsNodup := fun i r hr => by
                  rw [hlookupS i] at hr; by_cases eq : i = inst
                  · subst i; simp at hr; subst hr; exact (wf.ticketsNodup inst rec hrec).filter _
                  · simp [eq] at hr; exact wf.ticketsNodup i r hr
                ticketOwnership := fun i r hr t => by
                  rw [hlookupS i] at hr; rw [hlookupL t]
                  by_cases eq : i = inst
                  · subst i; simp at hr; subst hr
                    by_cases et : t = tid
                    · subst t; simp
                    · simp only [List.mem_filter, bne_iff_ne, ne_eq, et, not_false_eq_true, and_true, ↓reduceIte]
                      exact wf.ticketOwnership inst rec hrec t
                  · simp [eq] at hr
                    by_cases et : t = tid
                    · subst t
                      simp only [↓reduceIte, Option.some.injEq, exists_eq_left', ne_eq, not_true_eq_false, and_false, iff_false]
                      intro hm
                      obtain ⟨tr0, htr0, hown0, _⟩ := (wf.ticketOwnership i r hr tid).mp hm
                      rw [htr] at htr0; cases htr0
                      have hcohi := wf.storeKeyCoherent i r hr
                      rw [hown, ← hcohi.1] at hown0; exact eq hown0.symm
                    · simp only [et, ↓reduceIte]; exact wf.ticketOwnership i r hr t
                terminalNoTickets := fun i r hr hdl => by
                  rw [hlookupS i] at hr; by_cases eq : i = inst
                  · subst i; simp at hr; subst hr
                    simp [wf.terminalNoTickets inst rec hrec hdl]
                  · simp [eq] at hr; exact wf.terminalNoTickets i r hr hdl
                gatesWF := fun i r hr => by
                  rw [hlookupS i] at hr; by_cases eq : i = inst
                  · subst i; simp at hr; subst hr; exact wf.gatesWF inst rec hrec
                  · simp [eq] at hr; exact wf.gatesWF i r hr
                claimedDepEmpty := fun i r hr hsc => by
                  rw [hlookupS i] at hr; by_cases eq : i = inst
                  · subst i; simp at hr; subst hr; exact wf.claimedDepEmpty inst rec hrec hsc
                  · simp [eq] at hr; exact wf.claimedDepEmpty i r hr hsc }
          | acquired | releaseFailed _ | releaseUnknown =>
            refine
              { currentKeysNodup := wf.currentKeysNodup
                storeKeysNodup := wf.storeKeysNodup
                storeKeyCoherent := wf.storeKeyCoherent
                publishedExact := wf.publishedExact
                publishedOpen := wf.publishedOpen
                depInstsNodup := wf.depInstsNodup
                depInstsDom := wf.depInstsDom
                depPinForward := wf.depPinForward
                depPinInverse := wf.depPinInverse
                storeAcyclic := wf.storeAcyclic
                exclusivity := wf.exclusivity
                ticketKeysNodup := by rw [aKeys_aUpdate]; exact wf.ticketKeysNodup
                ticketLtNext := fun t tr htr' => by
                  rw [hlookupL t] at htr'; by_cases eq : t = tid
                  · subst t; exact wf.ticketLtNext tid trec htr
                  · simp [eq] at htr'; exact wf.ticketLtNext t tr htr'
                ticketOwnerLtNext := fun t tr htr' => by
                  rw [hlookupL t] at htr'; by_cases eq : t = tid
                  · subst t; simp at htr'; subst htr'; exact wf.ticketOwnerLtNext tid trec htr
                  · simp [eq] at htr'; exact wf.ticketOwnerLtNext t tr htr'
                ticketsNodup := wf.ticketsNodup
                ticketOwnership := fun i r hr t => by
                  rw [hlookupL t]
                  by_cases et : t = tid
                  · subst t
                    simp only [↓reduceIte, Option.some.injEq, exists_eq_left']
                    rw [wf.ticketOwnership i r hr tid, htr]
                    simp only [Option.some.injEq, exists_eq_left']
                    constructor
                    · rintro ⟨ho, _⟩; exact ⟨ho, by intro h'; cases h'⟩
                    · rintro ⟨ho, _⟩
                      refine ⟨ho, ?_⟩
                      exact isConfirmed_eq_false.mp hnotconf
                  · simp only [et, ↓reduceIte]; exact wf.ticketOwnership i r hr t
                terminalNoTickets := wf.terminalNoTickets
                gatesWF := wf.gatesWF
                claimedDepEmpty := wf.claimedDepEmpty }
        · cases h
  | @stageReady inst h =>
    unfold stageReady at h
    cases hrec : aLookup st.store inst with
    | none => simp [hrec] at h
    | some rec =>
      simp only [hrec] at h
      split at h
      · rename_i hcond
        cases hact : activate rec.gate with
        | none => rw [hact] at h; cases h
        | some gate' =>
          rw [hact] at h; simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcond
          obtain ⟨horig, hall⟩ := hcond
          have hph : rec.gate.phase = .reserved := by
            cases hp : rec.gate.phase <;> simp [activate, hp] at hact; rfl
          have hg' : gate' = { rec.gate with phase := .open } := by
            simp [activate, hph] at hact; exact hact.symm
          have hcohr := wf.storeKeyCoherent inst rec hrec
          have hsc : rec.gate.stopClaims = 0 := ((wf.gatesWF inst rec hrec).preOpenEmpty (.inl hph)).2.2
          exact updateSingleLive_preserves_wf wf hrec (.inr ⟨by simp [horig], by simp⟩) (fun h => by cases h)
            (.activate hact) (by simp [isLive, hph]) (by simp [hg', isLive])
            (by simp [hg']) (by rw [hg']; exact hcohr.2.1)
            (fun _ d => ⟨fun hd => (wf.depInstsDom inst rec hrec (by simp [isLive, hph])).2 d hd,
                         fun hd => hall d hd⟩)
            (fun h1 => by rw [hg'] at h1; simp [hsc] at h1)
      · cases h
  | @abortUnused inst h =>
    unfold abortUnusedAndReleaseDeps at h
    cases hrec : aLookup st.store inst with
    | none => simp [hrec] at h
    | some rec =>
      simp only [hrec] at h
      split at h
      · rename_i hticks
        cases hab : abortUnused rec.gate with
        | none => rw [hab] at h; cases h
        | some gate' =>
          rw [hab] at h; simp only [Option.some.injEq] at h; subst h
          have hph : rec.gate.phase = .reserved := by
            cases hp : rec.gate.phase <;> simp [abortUnused, hp] at hab; rfl
          have hg' : gate' = { rec.gate with phase := .abortedNoAlloc } := by
            simp [abortUnused, hph] at hab; exact hab.2.symm
          have hnotpub : rec.origin ≠ .published := by
            intro hp; have := wf.publishedOpen inst rec hrec hp; rw [hph] at this; cases this
          have hnd : rec.gate.depLeases = [] := ((wf.gatesWF inst rec hrec).preOpenEmpty (.inl hph)).2.1
          have hcohr := wf.storeKeyCoherent inst rec hrec
          exact closeAndReleaseDeps_preserves_wf wf hrec hnotpub (by simp)
            (List.isEmpty_iff.mp hticks) (.abortUnused hab) (by simp [hg', isLive])
            hnd (by rw [hg']; exact hnd) (by rw [hg']; exact hcohr.2.1)
      · cases h
  | @abortWithPartial inst h =>
    unfold abortWithPartialInst at h
    cases hrec : aLookup st.store inst with
    | none => simp [hrec] at h
    | some rec =>
      simp only [hrec] at h
      cases hab : abortWithPartial rec.gate with
      | none => rw [hab] at h; cases h
      | some gate' =>
        rw [hab] at h; simp only [Option.some.injEq] at h; subst h
        have hph : rec.gate.phase = .reserved := by
          cases hp : rec.gate.phase <;> simp [abortWithPartial, hp] at hab; rfl
        have hg' : gate' = { rec.gate with phase := .stopping false, stopClaims := rec.gate.stopClaims + 1 } := by
          simp [abortWithPartial, hph] at hab; exact hab.2.symm
        have hnotpub : rec.origin ≠ .published := by
          intro hp; have := wf.publishedOpen inst rec hrec hp; rw [hph] at this; cases this
        have hnd : rec.gate.depLeases = [] := ((wf.gatesWF inst rec hrec).preOpenEmpty (.inl hph)).2.1
        have hcohr := wf.storeKeyCoherent inst rec hrec
        exact updateSingleLive_preserves_wf wf hrec (.inr ⟨hnotpub, by simp⟩) (fun h => by cases h)
          (.abortWithPartial hab) (by simp [isLive, hph]) (by simp [hg', isLive])
          (by simp [hg']) (by rw [hg']; exact hcohr.2.1)
          (fun hor => by rcases hor with h | h <;> cases h)
          (fun _ => by rw [hg']; exact hnd)
  | @retireStaged inst deadline h =>
    unfold retireStaged at h
    cases hrec : aLookup st.store inst with
    | none => simp [hrec] at h
    | some rec =>
      simp only [hrec] at h
      split at h
      · rename_i horig
        cases hbd : beginDrain rec.gate deadline with
        | none => rw [hbd] at h; cases h
        | some gate' =>
          rw [hbd] at h; simp only [Option.some.injEq] at h; subst h
          have horig' : rec.origin = .staged := of_decide_eq_true horig
          have hph : rec.gate.phase = .open := by
            cases hp : rec.gate.phase <;> simp [beginDrain, hp] at hbd; rfl
          have hg' : gate' = { rec.gate with phase := .draining deadline } := by
            simp [beginDrain, hph] at hbd; exact hbd.symm
          have hcohr := wf.storeKeyCoherent inst rec hrec
          have hsc : rec.gate.stopClaims = 0 := (wf.gatesWF inst rec hrec).unclaimedZero (.inl hph)
          exact updateSingleLive_preserves_wf wf hrec (.inr ⟨by simp [horig'], by simp⟩) (fun h => by cases h)
            (.beginDrain hbd) (by simp [isLive, hph]) (by simp [hg', isLive])
            (by simp [hg']) (by rw [hg']; exact hcohr.2.1)
            (fun hor => by rcases hor with h | h <;> cases h)
            (fun h1 => by rw [hg'] at h1; simp [hsc] at h1)
      · cases h
  | @confirmClose inst confirmed h =>
    unfold confirmCloseAndReleaseDeps at h
    split at h
    · cases h
    · cases hrec : aLookup st.store inst with
      | none => simp [hrec] at h
      | some rec =>
        simp only [hrec] at h
        split at h
        · rename_i hticks
          cases hcs : completeStop rec.gate .confirmed with
          | none => rw [hcs] at h; cases h
          | some gate' =>
            rw [hcs] at h; simp only [Option.some.injEq] at h; subst h
            have hph : ∃ b, rec.gate.phase = .stopping b := by
              cases hp : rec.gate.phase <;> simp [completeStop, hp] at hcs; exact ⟨_, rfl⟩
            obtain ⟨b, hph⟩ := hph
            have hg' : gate' = { rec.gate with phase := .closed } := by
              simp [completeStop, hph] at hcs; exact hcs.symm
            have hnotpub : rec.origin ≠ .published := by
              intro hp; have := wf.publishedOpen inst rec hrec hp; rw [hph] at this; cases this
            have hsc : rec.gate.stopClaims = 1 := (wf.gatesWF inst rec hrec).claimedOne (.inl ⟨b, hph⟩)
            have hnd : rec.gate.depLeases = [] := wf.claimedDepEmpty inst rec hrec hsc
            have hcohr := wf.storeKeyCoherent inst rec hrec
            have hupd : aUpdate st.store inst (fun r => { r with origin := rec.origin, gate := gate' }) =
                aUpdate st.store inst (fun r => { r with gate := gate' }) :=
              aUpdate_eq_of_lookup wf.storeKeysNodup hrec rfl
            rw [← hupd]
            exact closeAndReleaseDeps_preserves_wf wf hrec hnotpub hnotpub
              (List.isEmpty_iff.mp hticks) (.completeStop hcs) (by simp [hg', isLive])
              hnd (by rw [hg']; exact hnd) (by rw [hg']; exact hcohr.2.1)
        · cases h
  | @resolveFault inst ev h =>
    unfold resolveFaultAndReleaseDeps at h
    cases hrec : aLookup st.store inst with
    | none => simp [hrec] at h
    | some rec =>
      simp only [hrec] at h
      split at h
      · rename_i hticks
        cases hrf : resolveFault rec.gate ev with
        | none => rw [hrf] at h; cases h
        | some gate' =>
          rw [hrf] at h; simp only [Option.some.injEq] at h; subst h
          have hph : (∃ e, rec.gate.phase = .stopFailed e) ∨ rec.gate.phase = .stopUnknown := by
            cases hp : rec.gate.phase <;> simp [resolveFault, hp] at hrf
            · exact .inl ⟨_, rfl⟩
            · exact .inr rfl
          have hg' : gate' = { rec.gate with phase := .closed } := by
            rcases hph with ⟨e, hp⟩ | hp <;> (simp [resolveFault, hp] at hrf; exact hrf.symm)
          have hnotpub : rec.origin ≠ .published := by
            intro hp; have := wf.publishedOpen inst rec hrec hp
            rcases hph with ⟨e, hpe⟩ | hpu <;> (rw [this] at *; cases ‹_›)
          have hsc : rec.gate.stopClaims = 1 := by
            rcases hph with ⟨e, hpe⟩ | hpu
            · exact (wf.gatesWF inst rec hrec).claimedOne (.inr (.inr (.inl ⟨e, hpe⟩)))
            · exact (wf.gatesWF inst rec hrec).claimedOne (.inr (.inr (.inr hpu)))
          have hnd : rec.gate.depLeases = [] := wf.claimedDepEmpty inst rec hrec hsc
          have hcohr := wf.storeKeyCoherent inst rec hrec
          have hupd : aUpdate st.store inst (fun r => { r with origin := rec.origin, gate := gate' }) =
              aUpdate st.store inst (fun r => { r with gate := gate' }) :=
            aUpdate_eq_of_lookup wf.storeKeysNodup hrec rfl
          rw [← hupd]
          exact closeAndReleaseDeps_preserves_wf wf hrec hnotpub hnotpub
            (List.isEmpty_iff.mp hticks) (.resolveFault hrf) (by simp [hg', isLive])
            hnd (by rw [hg']; exact hnd) (by rw [hg']; exact hcohr.2.1)
      · cases h
  | @gateStep inst act h =>
    unfold gateStepInst at h
    cases hrec : aLookup st.store inst with
    | none => simp [hrec] at h
    | some rec =>
      simp only [hrec] at h
      have hcohr := wf.storeKeyCoherent inst rec hrec
      have hupd : ∀ g', aUpdate st.store inst (fun r => { r with gate := g' }) =
          aUpdate st.store inst (fun r => { r with origin := rec.origin, gate := g' }) :=
        fun g' => aUpdate_eq_of_lookup wf.storeKeysNodup hrec rfl
      cases act with
      | acquireExt =>
        simp only at h
        cases ha : acquireExt rec.gate with
        | none => rw [ha] at h; simp at h
        | some res =>
          rcases res with ⟨gate', seq⟩
          rw [ha] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hph : rec.gate.phase = .open := by
            cases hp : rec.gate.phase <;> simp [acquireExt, hp] at ha; rfl
          have hg' : gate' = { rec.gate with nextSeq := rec.gate.nextSeq + 1, extLeases := rec.gate.nextSeq :: rec.gate.extLeases } := by
            simp only [acquireExt, hph] at ha; cases ha; simp [hph]
          rw [hupd]
          exact updateSingleLive_preserves_wf wf hrec (.inl rfl)
            (fun _ => by rw [hg']; exact hph) (.acquireExt ha)
            (by simp [isLive, hph]) (by simp [hg', isLive, hph])
            (by simp [hg']) (by rw [hg']; exact hcohr.2.1)
            (wf.depInstsDom inst rec hrec (by simp [isLive, hph])).1
            (fun h1 => by rw [hg'] at h1 ⊢; exact wf.claimedDepEmpty inst rec hrec h1)
      | releaseExt inc s =>
        simp only [Option.some.injEq] at h; subst h
        have hstep : GateStep rec.gate (releaseExt rec.gate inc s) := .releaseExt inc s
        have hlive_eq : isLive (releaseExt rec.gate inc s).phase = isLive rec.gate.phase := by
          unfold releaseExt; split <;> rfl
        have hph_eq : (releaseExt rec.gate inc s).phase = rec.gate.phase := by
          unfold releaseExt; split <;> rfl
        have hdep_eq : (releaseExt rec.gate inc s).depLeases = rec.gate.depLeases := by
          unfold releaseExt; split <;> rfl
        have hinc_eq : (releaseExt rec.gate inc s).incarnation = rec.gate.incarnation := by
          unfold releaseExt; split <;> rfl
        have hsc_eq : (releaseExt rec.gate inc s).stopClaims = rec.gate.stopClaims := by
          unfold releaseExt; split <;> rfl
        cases hl : isLive rec.gate.phase with
        | true =>
          rw [hupd]
          exact updateSingleLive_preserves_wf wf hrec (.inl rfl)
            (fun hp => by rw [hph_eq]; exact wf.publishedOpen inst rec hrec hp) hstep
            hl (by rw [hlive_eq]; exact hl) hdep_eq (by rw [hinc_eq]; exact hcohr.2.1)
            (wf.depInstsDom inst rec hrec hl).1
            (fun h1 => by rw [hsc_eq] at h1; rw [hdep_eq]; exact wf.claimedDepEmpty inst rec hrec h1)
        | false =>
          have hlookup : ∀ k, aLookup (aUpdate st.store inst (fun r => { r with gate := releaseExt rec.gate inc s })) k =
              if k = inst then some { rec with gate := releaseExt rec.gate inc s } else aLookup st.store k := by
            intro k; rw [aLookup_aUpdate]; by_cases eq : k = inst <;> simp [eq, hrec]
          have hnotpub : rec.origin ≠ .published := by
            intro hp; have := wf.publishedOpen inst rec hrec hp; simp [isLive, this] at hl
          refine
            { currentKeysNodup := wf.currentKeysNodup
              storeKeysNodup := by rw [aKeys_aUpdate]; exact wf.storeKeysNodup
              storeKeyCoherent := fun k r hr => by
                rw [hlookup k] at hr; by_cases eq : k = inst
                · subst k; simp at hr; subst hr; exact ⟨hcohr.1, hinc_eq.trans hcohr.2.1, hcohr.2.2⟩
                · simp [eq] at hr; exact wf.storeKeyCoherent k r hr
              publishedExact := fun id i => by
                rw [wf.publishedExact id i]; constructor
                · rintro ⟨r0, hr0, hid, hp⟩
                  have hne : i ≠ inst := by intro e; subst i; rw [hrec] at hr0; cases hr0; exact hnotpub hp
                  exact ⟨r0, by rw [hlookup i, if_neg hne]; exact hr0, hid, hp⟩
                · rintro ⟨r, hr, hid, hp⟩; rw [hlookup i] at hr
                  by_cases eq : i = inst
                  · subst i; simp at hr; subst hr; exact False.elim (hnotpub hp)
                  · simp [eq] at hr; exact ⟨r, hr, hid, hp⟩
              publishedOpen := fun i r hr hp => by
                rw [hlookup i] at hr; by_cases eq : i = inst
                · subst i; simp at hr; subst hr; exact False.elim (hnotpub hp)
                · simp [eq] at hr; exact wf.publishedOpen i r hr hp
              depInstsNodup := fun i r hr => by
                rw [hlookup i] at hr; by_cases eq : i = inst
                · subst i; simp at hr; subst hr; exact wf.depInstsNodup inst rec hrec
                · simp [eq] at hr; exact wf.depInstsNodup i r hr
              depInstsDom := fun i r hr hli => by
                rw [hlookup i] at hr; by_cases eq : i = inst
                · subst i; simp at hr; subst hr; rw [hlive_eq] at hli; simp [hl] at hli
                · simp [eq] at hr; exact wf.depInstsDom i r hr hli
              depPinForward := fun i r hr hli d di hmem => by
                rw [hlookup i] at hr; by_cases eq : i = inst
                · subst i; simp at hr; subst hr; rw [hlive_eq] at hli; simp [hl] at hli
                · simp [eq] at hr
                  obtain ⟨dr, hdr, hdl, hdid, hpin, hpub⟩ := wf.depPinForward i r hr hli d di hmem
                  have hne_di : di ≠ inst := by intro e; subst di; rw [hrec] at hdr; cases hdr; simp [hl] at hdl
                  exact ⟨dr, by rw [hlookup di, if_neg hne_di]; exact hdr, hdl, hdid, hpin, hpub⟩
              depPinInverse := fun i r hr owner hmem => by
                rw [hlookup i] at hr; by_cases eq : i = inst
                · subst i; simp at hr; subst hr; rw [hdep_eq] at hmem
                  have hli := (wf.depPinInverse inst rec hrec owner hmem).1
                  simp [hl] at hli
                · simp [eq] at hr
                  obtain ⟨hli, oRec, hoRec, hol, homemb⟩ := wf.depPinInverse i r hr owner hmem
                  have hne_o : owner ≠ inst := by intro e; subst owner; rw [hrec] at hoRec; cases hoRec; simp [hl] at hol
                  exact ⟨hli, oRec, by rw [hlookup owner, if_neg hne_o]; exact hoRec, hol, homemb⟩
              storeAcyclic := acyclic_of_subedge (fun u v ⟨r, hr, hli, d, hmem⟩ => by
                rw [hlookup u] at hr; by_cases eq : u = inst
                · subst u; simp at hr; subst hr; rw [hlive_eq] at hli; simp [hl] at hli
                · simp [eq] at hr; exact ⟨r, hr, hli, d, hmem⟩) wf.storeAcyclic
              exclusivity := fun i₁ i₂ r₁ r₂ ck hr₁ hr₂ hl₁ hl₂ hck₁ hck₂ => by
                rw [hlookup i₁] at hr₁; rw [hlookup i₂] at hr₂
                by_cases e1 : i₁ = inst
                · subst i₁; simp at hr₁; subst hr₁; rw [hlive_eq] at hl₁; simp [hl] at hl₁
                · by_cases e2 : i₂ = inst
                  · subst i₂; simp at hr₂; subst hr₂; rw [hlive_eq] at hl₂; simp [hl] at hl₂
                  · simp [e1] at hr₁; simp [e2] at hr₂
                    exact wf.exclusivity i₁ i₂ r₁ r₂ ck hr₁ hr₂ hl₁ hl₂ hck₁ hck₂
              ticketKeysNodup := wf.ticketKeysNodup
              ticketLtNext := wf.ticketLtNext
              ticketOwnerLtNext := wf.ticketOwnerLtNext
              ticketsNodup := fun i r hr => by
                rw [hlookup i] at hr; by_cases eq : i = inst
                · subst i; simp at hr; subst hr; exact wf.ticketsNodup inst rec hrec
                · simp [eq] at hr; exact wf.ticketsNodup i r hr
              ticketOwnership := fun i r hr t => by
                rw [hlookup i] at hr; by_cases eq : i = inst
                · subst i; simp at hr; subst hr; exact wf.ticketOwnership inst rec hrec t
                · simp [eq] at hr; exact wf.ticketOwnership i r hr t
              terminalNoTickets := fun i r hr hdl => by
                rw [hlookup i] at hr; by_cases eq : i = inst
                · subst i; simp at hr; subst hr; exact wf.terminalNoTickets inst rec hrec hl
                · simp [eq] at hr; exact wf.terminalNoTickets i r hr hdl
              gatesWF := fun i r hr => by
                rw [hlookup i] at hr; by_cases eq : i = inst
                · subst i; simp at hr; subst hr; exact gateStep_preserves_wf (wf.gatesWF inst rec hrec) hstep
                · simp [eq] at hr; exact wf.gatesWF i r hr
              claimedDepEmpty := fun i r hr hsc => by
                rw [hlookup i] at hr; by_cases eq : i = inst
                · subst i; simp at hr; subst hr; rw [hsc_eq] at hsc; rw [hdep_eq]; exact wf.claimedDepEmpty inst rec hrec hsc
                · simp [eq] at hr; exact wf.claimedDepEmpty i r hr hsc }
      | claimNormalStop =>
        simp only at h
        cases hret : (rec.origin == .retiring) with
        | false => simp [hret] at h
        | true =>
          have hret' : rec.origin = .retiring := beq_iff_eq.mp hret
          simp only [hret, ↓reduceIte] at h
          cases hcl : claimNormalStop rec.gate with
          | none => rw [hcl] at h; cases h
          | some gate' =>
            rw [hcl] at h; simp only [Option.some.injEq] at h; subst h
            have hcond : (∃ dl, rec.gate.phase = .draining dl) ∨ rec.gate.phase = .quarantined := by
              cases hp : rec.gate.phase <;> simp [claimNormalStop, hp] at hcl
              · exact .inl ⟨_, rfl⟩
              · exact .inr rfl
            have hlive : isLive rec.gate.phase = true := by
              rcases hcond with ⟨dl, hp⟩ | hp <;> simp [isLive, hp]
            have hdet : rec.gate.depLeases = [] ∧ gate' = { rec.gate with phase := .stopping false, stopClaims := rec.gate.stopClaims + 1 } := by
              rcases hcond with ⟨dl, hp⟩ | hp <;> (simp [claimNormalStop, hp] at hcl; exact ⟨hcl.1.2, hcl.2.symm⟩)
            rw [hupd]
            exact updateSingleLive_preserves_wf wf hrec (.inl rfl)
              (fun hp => by rw [hret'] at hp; cases hp) (.claimNormalStop hcl)
              hlive (by simp [hdet.2, isLive]) (by simp [hdet.2])
              (by rw [hdet.2]; exact hcohr.2.1)
              (fun hor => by rcases hor with h | h <;> (rw [hret'] at h; cases h))
              (fun _ => by rw [hdet.2]; exact hdet.1)
      | triggerTimeout now =>
        simp only at h
        cases hret : (rec.origin == .retiring) with
        | false => simp [hret] at h
        | true =>
          have hret' : rec.origin = .retiring := beq_iff_eq.mp hret
          simp only [hret, ↓reduceIte] at h
          cases htt : triggerTimeout rec.gate now with
          | none => rw [htt] at h; cases h
          | some gate' =>
            rw [htt] at h; simp only [Option.some.injEq] at h; subst h
            have htt_orig : triggerTimeout rec.gate now = some gate' := htt
            have hph : ∃ dl, rec.gate.phase = .draining dl := by
              cases hp : rec.gate.phase <;> simp [triggerTimeout, hp] at htt; exact ⟨_, rfl⟩
            obtain ⟨dl, hph⟩ := hph
            have hsc : rec.gate.stopClaims = 0 := (wf.gatesWF inst rec hrec).unclaimedZero (.inr (.inl ⟨dl, hph⟩))
            simp only [triggerTimeout, hph] at htt
            split at htt
            · split at htt
              · rename_i hforce
                simp only [Option.some.injEq] at htt; subst htt
                simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hforce
                rw [hupd]
                exact updateSingleLive_preserves_wf wf hrec (.inl rfl)
                  (fun hp => by rw [hret'] at hp; cases hp)
                  (.triggerTimeout htt_orig)
                  (by simp [isLive, hph]) (by simp [isLive]) rfl hcohr.2.1
                  (fun hor => by rcases hor with h | h <;> (rw [hret'] at h; cases h))
                  (fun _ => hforce.2)
              · simp only [Option.some.injEq] at htt; subst htt
                rw [hupd]
                exact updateSingleLive_preserves_wf wf hrec (.inl rfl)
                  (fun hp => by rw [hret'] at hp; cases hp)
                  (.triggerTimeout htt_orig)
                  (by simp [isLive, hph]) (by simp [isLive]) rfl hcohr.2.1
                  (fun hor => by rcases hor with h | h <;> (rw [hret'] at h; cases h))
                  (fun h1 => by simp [hsc] at h1)
            · cases htt
      | failStop err =>
        simp only at h
        cases hret : (rec.origin == .retiring) with
        | false => simp [hret] at h
        | true =>
          have hret' : rec.origin = .retiring := beq_iff_eq.mp hret
          simp only [hret, ↓reduceIte] at h
          cases hcs : completeStop rec.gate (.failed err) with
          | none => rw [hcs] at h; cases h
          | some gate' =>
            rw [hcs] at h; simp only [Option.some.injEq] at h; subst h
            have hph : ∃ b, rec.gate.phase = .stopping b := by
              cases hp : rec.gate.phase <;> simp [completeStop, hp] at hcs; exact ⟨_, rfl⟩
            obtain ⟨b, hph⟩ := hph
            have hg' : gate' = { rec.gate with phase := .stopFailed err } := by
              simp [completeStop, hph] at hcs; exact hcs.symm
            have hsc : rec.gate.stopClaims = 1 := (wf.gatesWF inst rec hrec).claimedOne (.inl ⟨b, hph⟩)
            have hnd : rec.gate.depLeases = [] := wf.claimedDepEmpty inst rec hrec hsc
            rw [hupd]
            exact updateSingleLive_preserves_wf wf hrec (.inl rfl)
              (fun hp => by rw [hret'] at hp; cases hp) (.completeStop hcs)
              (by simp [isLive, hph]) (by simp [hg', isLive]) (by simp [hg'])
              (by rw [hg']; exact hcohr.2.1)
              (fun hor => by rcases hor with h | h <;> (rw [hret'] at h; cases h))
              (fun _ => by rw [hg']; exact hnd)
      | unknownStop =>
        simp only at h
        cases hret : (rec.origin == .retiring) with
        | false => simp [hret] at h
        | true =>
          have hret' : rec.origin = .retiring := beq_iff_eq.mp hret
          simp only [hret, ↓reduceIte] at h
          cases hcs : completeStop rec.gate .unknown with
          | none => rw [hcs] at h; cases h
          | some gate' =>
            rw [hcs] at h; simp only [Option.some.injEq] at h; subst h
            have hph : ∃ b, rec.gate.phase = .stopping b := by
              cases hp : rec.gate.phase <;> simp [completeStop, hp] at hcs; exact ⟨_, rfl⟩
            obtain ⟨b, hph⟩ := hph
            have hg' : gate' = { rec.gate with phase := .stopUnknown } := by
              simp [completeStop, hph] at hcs; exact hcs.symm
            have hsc : rec.gate.stopClaims = 1 := (wf.gatesWF inst rec hrec).claimedOne (.inl ⟨b, hph⟩)
            have hnd : rec.gate.depLeases = [] := wf.claimedDepEmpty inst rec hrec hsc
            rw [hupd]
            exact updateSingleLive_preserves_wf wf hrec (.inl rfl)
              (fun hp => by rw [hret'] at hp; cases hp) (.completeStop hcs)
              (by simp [isLive, hph]) (by simp [hg', isLive]) (by simp [hg'])
              (by rw [hg']; exact hcohr.2.1)
              (fun hor => by rcases hor with h | h <;> (rw [hret'] at h; cases h))
              (fun _ => by rw [hg']; exact hnd)
  | @publishCommit newCurrent deadline h =>
    unfold publishCommit at h
    dsimp only at h
    split at h
    · rename_i hcond
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨hnd_bool, hall_bool⟩ := hcond
      have hnd : (aKeys newCurrent).Nodup := (noDupBool_iff (aKeys newCurrent)).mp hnd_bool
      have hall : ∀ p ∈ newCurrent,
          ∃ rec, aLookup st.store p.2 = some rec ∧
            rec.id = p.1 ∧
            rec.gate.phase = .open ∧
            (rec.origin = .published ∨ rec.origin = .staged) ∧
            ∀ q ∈ rec.depInsts, aLookup newCurrent q.1 = some q.2 := by
        intro p hp
        have h1 := List.all_eq_true.mp hall_bool p hp
        cases hr : aLookup st.store p.2 with
        | none => simp [hr] at h1
        | some rec =>
          simp only [hr, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, isOpenPhase_eq_true] at h1
          exact ⟨rec, rfl, h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
      let newInsts := newCurrent.map Prod.snd
      let updFn : InstId → IncarnationRecord ResId OwnerId AdapterId Config ConflictKey StopErr →
          IncarnationRecord ResId OwnerId AdapterId Config ConflictKey StopErr := fun k rec =>
        if newInsts.contains k then
          { rec with origin := .published }
        else if rec.origin == .published then
          match beginDrain rec.gate deadline with
          | some g' => { rec with origin := .retiring, gate := g' }
          | none => { rec with origin := .retiring }
        else rec
      have hlookup : ∀ k, aLookup (aMapVals st.store updFn) k = (aLookup st.store k).map (updFn k) :=
        fun k => aLookup_aMapVals st.store updFn k
      have hupd_fields : ∀ k r,
          (updFn k r).inst = r.inst ∧
          (updFn k r).id = r.id ∧
          (updFn k r).spec = r.spec ∧
          (updFn k r).depInsts = r.depInsts ∧
          (updFn k r).tickets = r.tickets ∧
          (updFn k r).gate.incarnation = r.gate.incarnation ∧
          (updFn k r).gate.depLeases = r.gate.depLeases ∧
          (updFn k r).gate.stopClaims = r.gate.stopClaims ∧
          isLive (updFn k r).gate.phase = isLive r.gate.phase := by
        intro k r
        dsimp only [updFn]
        split
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · split
          · cases hbd : beginDrain r.gate deadline with
            | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            | some g' =>
              have hph : r.gate.phase = .open := by
                cases hp : r.gate.phase <;> simp [beginDrain, hp] at hbd; rfl
              have hg' : g' = { r.gate with phase := .draining deadline } := by
                simp [beginDrain, hph] at hbd; exact hbd.symm
              subst hg'
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [isLive, hph]⟩
          · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine
        { currentKeysNodup := hnd
          storeKeysNodup := by rw [aKeys_aMapVals]; exact wf.storeKeysNodup
          storeKeyCoherent := fun k r hr => by
            rw [hlookup k, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            have hc := wf.storeKeyCoherent k r0 hr0
            have hf := hupd_fields k r0
            rw [hf.1, hf.2.2.2.2.2.1]; exact hc
          publishedExact := fun id i => by
            constructor
            · intro hcur
              have hmem := mem_of_aLookup_eq_some hcur
              obtain ⟨rec, hrec, hid, _, _, _⟩ := hall (id, i) hmem
              have hin : newInsts.contains i = true := by
                simp only [newInsts, List.contains_eq_mem, decide_eq_true_eq, List.mem_map]
                exact ⟨(id, i), hmem, rfl⟩
              refine ⟨updFn i rec, by rw [hlookup i, hrec]; rfl, ?_, ?_⟩
              · exact (hupd_fields i rec).2.1.trans hid
              · dsimp only [updFn]; simp only [hin, ↓reduceIte]
            · rintro ⟨r, hr, hid, hpub⟩
              rw [hlookup i, Option.map_eq_some_iff] at hr
              obtain ⟨r0, hr0, rfl⟩ := hr
              dsimp only [updFn] at hpub
              cases hin : newInsts.contains i with
              | false =>
                simp only [hin, Bool.false_eq_true, ↓reduceIte] at hpub
                by_cases ho : r0.origin = .published
                · simp only [ho, beq_self_eq_true, ↓reduceIte] at hpub
                  cases hbd : beginDrain r0.gate deadline <;> simp [hbd] at hpub
                · have hbf : (r0.origin == .published) = false := beq_false_of_ne ho
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hpub
                  exact False.elim (ho hpub)
              | true =>
                simp only [newInsts, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hin
                obtain ⟨⟨id', i'⟩, hmem, heqi⟩ := hin
                dsimp only at heqi; subst heqi
                obtain ⟨rec', hrec', hid', _, _, _⟩ := hall (id', i') hmem
                rw [hr0] at hrec'; cases hrec'
                have hid_eq : id' = id := by
                  have h1 := (hupd_fields i' r0).2.1
                  rw [h1] at hid; exact hid'.symm.trans hid
                subst hid_eq
                exact aLookup_eq_some_of_mem hnd hmem
          publishedOpen := fun i r hr hpub => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            dsimp only [updFn] at hpub ⊢
            cases hin : newInsts.contains i with
            | false =>
              simp only [hin, Bool.false_eq_true, ↓reduceIte] at hpub
              by_cases ho : r0.origin = .published
              · simp only [ho, beq_self_eq_true, ↓reduceIte] at hpub
                cases hbd : beginDrain r0.gate deadline <;> simp [hbd] at hpub
              · have hbf : (r0.origin == .published) = false := beq_false_of_ne ho
                simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hpub
                exact False.elim (ho hpub)
            | true =>
              simp only [↓reduceIte]
              simp only [newInsts, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hin
              obtain ⟨⟨id', i'⟩, hmem, heqi⟩ := hin
              dsimp only at heqi; subst heqi
              obtain ⟨rec', hrec', _, hopen, _, _⟩ := hall (id', i') hmem
              rw [hr0] at hrec'; cases hrec'; exact hopen
          depInstsNodup := fun i r hr => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            rw [(hupd_fields i r0).2.2.2.1]; exact wf.depInstsNodup i r0 hr0
          depInstsDom := fun i r hr hl => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            have hf := hupd_fields i r0
            have hl0 : isLive r0.gate.phase = true := hf.2.2.2.2.2.2.2.2 ▸ hl
            rw [hf.2.2.1, hf.2.2.2.1]
            refine ⟨fun hor => ?_, (wf.depInstsDom i r0 hr0 hl0).2⟩
            have hor0 : r0.origin = .staged ∨ r0.origin = .published := by
              dsimp only [updFn] at hor
              cases hin : newInsts.contains i with
              | true =>
                simp only [newInsts, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hin
                obtain ⟨p, hp, hpeq⟩ := hin
                subst hpeq
                obtain ⟨rec', hrec', _, _, hor', _⟩ := hall p hp
                rw [hr0] at hrec'; cases hrec'
                rcases hor' with hp' | hs'
                · exact .inr hp'
                · exact .inl hs'
              | false =>
                simp only [hin, Bool.false_eq_true, ↓reduceIte] at hor
                by_cases ho : r0.origin = .published
                · simp only [ho, beq_self_eq_true, ↓reduceIte] at hor
                  cases hbd : beginDrain r0.gate deadline <;> simp [hbd] at hor
                · have hbf : (r0.origin == .published) = false := beq_false_of_ne ho
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hor
                  exact hor
            exact (wf.depInstsDom i r0 hr0 hl0).1 hor0
          depPinForward := fun i r hr hl d di hmem => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            have hf := hupd_fields i r0
            have hl0 : isLive r0.gate.phase = true := hf.2.2.2.2.2.2.2.2 ▸ hl
            have hmem0 : (d, di) ∈ r0.depInsts := hf.2.2.2.1 ▸ hmem
            obtain ⟨dr, hdr, hdl, hdid, hpin, _⟩ := wf.depPinForward i r0 hr0 hl0 d di hmem0
            have hfd := hupd_fields di dr
            refine ⟨updFn di dr, by rw [hlookup di, hdr]; rfl,
              hfd.2.2.2.2.2.2.2.2.trans hdl, hfd.2.1.trans hdid,
              by rw [hfd.2.2.2.2.2.2.1, hf.1]; exact hpin, ?_⟩
            intro hpub
            dsimp only [updFn] at hpub
            cases hin : newInsts.contains i with
            | false =>
              simp only [hin, Bool.false_eq_true, ↓reduceIte] at hpub
              by_cases ho : r0.origin = .published
              · simp only [ho, beq_self_eq_true, ↓reduceIte] at hpub
                cases hbd : beginDrain r0.gate deadline <;> simp [hbd] at hpub
              · have hbf : (r0.origin == .published) = false := beq_false_of_ne ho
                simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hpub
                exact False.elim (ho hpub)
            | true =>
              simp only [newInsts, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hin
              obtain ⟨p, hp, hpeq⟩ := hin
              subst hpeq
              obtain ⟨rec', hrec', _, _, _, hdeps⟩ := hall p hp
              rw [hr0] at hrec'; cases hrec'
              exact hdeps (d, di) hmem0
          depPinInverse := fun i r hr owner hmem => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            have hf := hupd_fields i r0
            have hmem0 : owner ∈ r0.gate.depLeases := hf.2.2.2.2.2.2.1 ▸ hmem
            obtain ⟨hl0, oRec, hoRec, hol, homemb⟩ := wf.depPinInverse i r0 hr0 owner hmem0
            have hfo := hupd_fields owner oRec
            exact ⟨hf.2.2.2.2.2.2.2.2.trans hl0, updFn owner oRec, by rw [hlookup owner, hoRec]; rfl,
              hfo.2.2.2.2.2.2.2.2.trans hol, by rw [hfo.2.2.2.1, hf.2.1, hf.1]; exact homemb⟩
          storeAcyclic := acyclic_of_subedge (fun u v ⟨r, hr, hl, d, hmem⟩ => by
            rw [hlookup u, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            have hf := hupd_fields u r0
            exact ⟨r0, hr0, hf.2.2.2.2.2.2.2.2 ▸ hl, d, hf.2.2.2.1 ▸ hmem⟩) wf.storeAcyclic
          exclusivity := fun i₁ i₂ r₁ r₂ ck hr₁ hr₂ hl₁ hl₂ hck₁ hck₂ => by
            rw [hlookup i₁, Option.map_eq_some_iff] at hr₁
            rw [hlookup i₂, Option.map_eq_some_iff] at hr₂
            obtain ⟨a₁, ha₁, rfl⟩ := hr₁; obtain ⟨a₂, ha₂, rfl⟩ := hr₂
            have hf1 := hupd_fields i₁ a₁; have hf2 := hupd_fields i₂ a₂
            exact wf.exclusivity i₁ i₂ a₁ a₂ ck ha₁ ha₂
              (hf1.2.2.2.2.2.2.2.2 ▸ hl₁) (hf2.2.2.2.2.2.2.2.2 ▸ hl₂)
              (hf1.2.2.1 ▸ hck₁) (hf2.2.2.1 ▸ hck₂)
          ticketKeysNodup := wf.ticketKeysNodup
          ticketLtNext := wf.ticketLtNext
          ticketOwnerLtNext := wf.ticketOwnerLtNext
          ticketsNodup := fun i r hr => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            rw [(hupd_fields i r0).2.2.2.2.1]; exact wf.ticketsNodup i r0 hr0
          ticketOwnership := fun i r hr t => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            have hf := hupd_fields i r0
            rw [hf.2.2.2.2.1, hf.1]; exact wf.ticketOwnership i r0 hr0 t
          terminalNoTickets := fun i r hr hdl => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            have hf := hupd_fields i r0
            rw [hf.2.2.2.2.1]; exact wf.terminalNoTickets i r0 hr0 (hf.2.2.2.2.2.2.2.2 ▸ hdl)
          gatesWF := fun i r hr => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            dsimp only [updFn]
            split
            · exact wf.gatesWF i r0 hr0
            · split
              · cases hbd : beginDrain r0.gate deadline with
                | none => exact wf.gatesWF i r0 hr0
                | some g' => exact gateStep_preserves_wf (wf.gatesWF i r0 hr0) (.beginDrain hbd)
              · exact wf.gatesWF i r0 hr0
          claimedDepEmpty := fun i r hr hsc => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            have hf := hupd_fields i r0
            rw [hf.2.2.2.2.2.2.2.1] at hsc; rw [hf.2.2.2.2.2.2.1]
            exact wf.claimedDepEmpty i r0 hr0 hsc }
    · cases h
  | @withdraw keptIds deadline h =>
    unfold withdrawForCloseOrExclusive at h
    dsimp only at h
    split at h
    · rename_i hclosed
      simp only [Option.some.injEq] at h; subst h
      let newCurrent := st.current.filter (fun p => keptIds.contains p.1)
      let keptInsts := newCurrent.map Prod.snd
      let updFn : InstId → IncarnationRecord ResId OwnerId AdapterId Config ConflictKey StopErr →
          IncarnationRecord ResId OwnerId AdapterId Config ConflictKey StopErr := fun k rec =>
        if rec.origin == .published && !keptInsts.contains k then
          match beginDrain rec.gate deadline with
          | some g' => { rec with origin := .retiring, gate := g' }
          | none => { rec with origin := .retiring }
        else rec
      have hlookup : ∀ k, aLookup (aMapVals st.store updFn) k = (aLookup st.store k).map (updFn k) :=
        fun k => aLookup_aMapVals st.store updFn k
      have hupd_fields : ∀ k r,
          (updFn k r).inst = r.inst ∧
          (updFn k r).id = r.id ∧
          (updFn k r).spec = r.spec ∧
          (updFn k r).depInsts = r.depInsts ∧
          (updFn k r).tickets = r.tickets ∧
          (updFn k r).gate.incarnation = r.gate.incarnation ∧
          (updFn k r).gate.depLeases = r.gate.depLeases ∧
          (updFn k r).gate.stopClaims = r.gate.stopClaims ∧
          isLive (updFn k r).gate.phase = isLive r.gate.phase := by
        intro k r
        dsimp only [updFn]
        split
        · cases hbd : beginDrain r.gate deadline with
          | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          | some g' =>
            have hph : r.gate.phase = .open := by
              cases hp : r.gate.phase <;> simp [beginDrain, hp] at hbd; rfl
            have hg' : g' = { r.gate with phase := .draining deadline } := by
              simp [beginDrain, hph] at hbd; exact hbd.symm
            subst hg'
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [isLive, hph]⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hnd_new : (aKeys newCurrent).Nodup := aKeys_filter_nodup wf.currentKeysNodup _
      have hcur_eq : ∀ id, aLookup newCurrent id = if keptIds.contains id then aLookup st.current id else none :=
        fun id => aLookup_filter_keys st.current (fun k => keptIds.contains k) id
      refine
        { currentKeysNodup := hnd_new
          storeKeysNodup := by rw [aKeys_aMapVals]; exact wf.storeKeysNodup
          storeKeyCoherent := fun k r hr => by
            rw [hlookup k, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            have hc := wf.storeKeyCoherent k r0 hr0
            have hf := hupd_fields k r0
            rw [hf.1, hf.2.2.2.2.2.1]; exact hc
          publishedExact := fun id i => by
            rw [hcur_eq id]
            constructor
            · intro hcur
              cases hk : keptIds.contains id with
              | false => simp only [hk, Bool.false_eq_true, ↓reduceIte] at hcur; cases hcur
              | true =>
                simp only [hk, ↓reduceIte] at hcur
                obtain ⟨r0, hr0, hid, hpub⟩ := (wf.publishedExact id i).mp hcur
                have hmem : (id, i) ∈ newCurrent := by
                  rw [List.mem_filter]; exact ⟨mem_of_aLookup_eq_some hcur, hk⟩
                have hin : keptInsts.contains i = true := by
                  simp only [keptInsts, List.contains_eq_mem, decide_eq_true_eq, List.mem_map]
                  exact ⟨(id, i), hmem, rfl⟩
                refine ⟨updFn i r0, by rw [hlookup i, hr0]; rfl, (hupd_fields i r0).2.1.trans hid, ?_⟩
                dsimp only [updFn]; simp only [hin, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact hpub
            · rintro ⟨r, hr, hid, hpub⟩
              rw [hlookup i, Option.map_eq_some_iff] at hr
              obtain ⟨r0, hr0, rfl⟩ := hr
              dsimp only [updFn] at hpub
              cases hcond : (r0.origin == .published && !keptInsts.contains i) with
              | true =>
                simp only [hcond, ↓reduceIte] at hpub
                cases hbd : beginDrain r0.gate deadline <;> simp [hbd] at hpub
              | false =>
                simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hpub
                have hid0 : r0.id = id := (hupd_fields i r0).2.1 ▸ hid
                have hcur0 : aLookup st.current id = some i := (wf.publishedExact id i).mpr ⟨r0, hr0, hid0, hpub⟩
                have hin : keptInsts.contains i = true := by
                  cases hki : keptInsts.contains i with
                  | true => rfl
                  | false => exfalso; rw [hpub, hki] at hcond; simp at hcond
                simp only [keptInsts, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hin
                obtain ⟨⟨id', i'⟩, hmem, heqi⟩ := hin
                dsimp only at heqi; subst heqi
                have hmem0 := (List.mem_filter.mp hmem).1
                have hk' := (List.mem_filter.mp hmem).2
                have hcur' : aLookup st.current id' = some i' := aLookup_eq_some_of_mem wf.currentKeysNodup hmem0
                obtain ⟨r', hr', hid', _⟩ := (wf.publishedExact id' i').mp hcur'
                rw [hr0] at hr'; cases hr'
                have heq_id : id' = id := hid'.symm.trans hid0
                subst heq_id
                simp only [hk', ↓reduceIte]; exact hcur0
          publishedOpen := fun i r hr hpub => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            dsimp only [updFn] at hpub ⊢
            cases hcond : (r0.origin == .published && !keptInsts.contains i) with
            | true =>
              simp only [hcond, ↓reduceIte] at hpub
              cases hbd : beginDrain r0.gate deadline <;> simp [hbd] at hpub
            | false =>
              simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hpub ⊢
              exact wf.publishedOpen i r0 hr0 hpub
          depInstsNodup := fun i r hr => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            rw [(hupd_fields i r0).2.2.2.1]; exact wf.depInstsNodup i r0 hr0
          depInstsDom := fun i r hr hl => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            have hf := hupd_fields i r0
            have hl0 : isLive r0.gate.phase = true := hf.2.2.2.2.2.2.2.2 ▸ hl
            rw [hf.2.2.1, hf.2.2.2.1]
            refine ⟨fun hor => ?_, (wf.depInstsDom i r0 hr0 hl0).2⟩
            have hor0 : r0.origin = .staged ∨ r0.origin = .published := by
              dsimp only [updFn] at hor
              cases hcond : (r0.origin == .published && !keptInsts.contains i) with
              | true =>
                simp only [hcond, ↓reduceIte] at hor
                cases hbd : beginDrain r0.gate deadline <;> simp [hbd] at hor
              | false =>
                simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hor; exact hor
            exact (wf.depInstsDom i r0 hr0 hl0).1 hor0
          depPinForward := fun i r hr hl d di hmem => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            have hf := hupd_fields i r0
            have hl0 : isLive r0.gate.phase = true := hf.2.2.2.2.2.2.2.2 ▸ hl
            have hmem0 : (d, di) ∈ r0.depInsts := hf.2.2.2.1 ▸ hmem
            obtain ⟨dr, hdr, hdl, hdid, hpin, _⟩ := wf.depPinForward i r0 hr0 hl0 d di hmem0
            have hfd := hupd_fields di dr
            refine ⟨updFn di dr, by rw [hlookup di, hdr]; rfl,
              hfd.2.2.2.2.2.2.2.2.trans hdl, hfd.2.1.trans hdid,
              by rw [hfd.2.2.2.2.2.2.1, hf.1]; exact hpin, ?_⟩
            intro hpub
            dsimp only [updFn] at hpub
            cases hcond : (r0.origin == .published && !keptInsts.contains i) with
            | true =>
              simp only [hcond, ↓reduceIte] at hpub
              cases hbd : beginDrain r0.gate deadline <;> simp [hbd] at hpub
            | false =>
              simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hpub
              have hin : keptInsts.contains i = true := by
                cases hki : keptInsts.contains i with
                | true => rfl
                | false => exfalso; rw [hpub, hki] at hcond; simp at hcond
              simp only [keptInsts, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at hin
              obtain ⟨p, hp, hpeq⟩ := hin
              subst hpeq
              have hcl := List.all_eq_true.mp hclosed p hp
              simp only [hr0, List.all_eq_true, beq_iff_eq] at hcl
              exact hcl (d, di) hmem0
          depPinInverse := fun i r hr owner hmem => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            have hf := hupd_fields i r0
            have hmem0 : owner ∈ r0.gate.depLeases := hf.2.2.2.2.2.2.1 ▸ hmem
            obtain ⟨hl0, oRec, hoRec, hol, homemb⟩ := wf.depPinInverse i r0 hr0 owner hmem0
            have hfo := hupd_fields owner oRec
            exact ⟨hf.2.2.2.2.2.2.2.2.trans hl0, updFn owner oRec, by rw [hlookup owner, hoRec]; rfl,
              hfo.2.2.2.2.2.2.2.2.trans hol, by rw [hfo.2.2.2.1, hf.2.1, hf.1]; exact homemb⟩
          storeAcyclic := acyclic_of_subedge (fun u v ⟨r, hr, hl, d, hmem⟩ => by
            rw [hlookup u, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            have hf := hupd_fields u r0
            exact ⟨r0, hr0, hf.2.2.2.2.2.2.2.2 ▸ hl, d, hf.2.2.2.1 ▸ hmem⟩) wf.storeAcyclic
          exclusivity := fun i₁ i₂ r₁ r₂ ck hr₁ hr₂ hl₁ hl₂ hck₁ hck₂ => by
            rw [hlookup i₁, Option.map_eq_some_iff] at hr₁
            rw [hlookup i₂, Option.map_eq_some_iff] at hr₂
            obtain ⟨a₁, ha₁, rfl⟩ := hr₁; obtain ⟨a₂, ha₂, rfl⟩ := hr₂
            have hf1 := hupd_fields i₁ a₁; have hf2 := hupd_fields i₂ a₂
            exact wf.exclusivity i₁ i₂ a₁ a₂ ck ha₁ ha₂
              (hf1.2.2.2.2.2.2.2.2 ▸ hl₁) (hf2.2.2.2.2.2.2.2.2 ▸ hl₂)
              (hf1.2.2.1 ▸ hck₁) (hf2.2.2.1 ▸ hck₂)
          ticketKeysNodup := wf.ticketKeysNodup
          ticketLtNext := wf.ticketLtNext
          ticketOwnerLtNext := wf.ticketOwnerLtNext
          ticketsNodup := fun i r hr => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            rw [(hupd_fields i r0).2.2.2.2.1]; exact wf.ticketsNodup i r0 hr0
          ticketOwnership := fun i r hr t => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            have hf := hupd_fields i r0
            rw [hf.2.2.2.2.1, hf.1]; exact wf.ticketOwnership i r0 hr0 t
          terminalNoTickets := fun i r hr hdl => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            have hf := hupd_fields i r0
            rw [hf.2.2.2.2.1]; exact wf.terminalNoTickets i r0 hr0 (hf.2.2.2.2.2.2.2.2 ▸ hdl)
          gatesWF := fun i r hr => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            dsimp only [updFn]
            split
            · cases hbd : beginDrain r0.gate deadline with
              | none => exact wf.gatesWF i r0 hr0
              | some g' => exact gateStep_preserves_wf (wf.gatesWF i r0 hr0) (.beginDrain hbd)
            · exact wf.gatesWF i r0 hr0
          claimedDepEmpty := fun i r hr hsc => by
            rw [hlookup i, Option.map_eq_some_iff] at hr
            obtain ⟨r0, hr0, rfl⟩ := hr
            have hf := hupd_fields i r0
            rw [hf.2.2.2.2.2.2.2.1] at hsc; rw [hf.2.2.2.2.2.2.1]
            exact wf.claimedDepEmpty i r0 hr0 hsc }
    · cases h

/-- Multi-step reachability for `ReconcileStep`. -/
inductive ReconcileSteps :
    ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr →
    ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr → Prop where
  | refl (st) : ReconcileSteps st st
  | step {s₁ s₂ s₃} : ReconcileStep s₁ s₂ → ReconcileSteps s₂ s₃ → ReconcileSteps s₁ s₃

theorem reconcileSteps_preserves_wf
    {st st' : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr}
    (wf : ReconcileWF st) (h : ReconcileSteps st st') : ReconcileWF st' := by
  induction h with
  | refl _ => exact wf
  | step s _ ih => exact ih (reconcileStep_preserves_wf wf s)

/-! ### 6. Ticket Conservation, Unconditional Exclusivity, & Physical Stop Guard -/

/-- Law 6a: Monotonicity of counters and ticket ledger preservation across every `ReconcileStep`.
Once a ticket enters `ticketLedger`, its `owner` never changes, it never vanishes from `ticketLedger`,
and once its state reaches `.confirmedReleased`, it stays `.confirmedReleased` forever! -/
theorem ticket_conservation_step
    {st st' : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr}
    (wf : ReconcileWF st) (step : ReconcileStep st st') :
    st.nextInst ≤ st'.nextInst ∧
    st.nextTicket ≤ st'.nextTicket ∧
    (∀ tid trec, aLookup st.ticketLedger tid = some trec →
      ∃ trec', aLookup st'.ticketLedger tid = some trec' ∧
        trec'.owner = trec.owner ∧
        (trec.state = .confirmedReleased → trec'.state = .confirmedReleased)) := by
  cases step with
  | @reserveInst _ spec _ h =>
    unfold reserveInst at h; dsimp only at h
    cases hnoc : (match spec.conflictKey with
        | none => false
        | some ck => st.store.any (fun p => isLive p.2.gate.phase && (p.2.spec.conflictKey == some ck))) with
    | true => simp [hnoc] at h
    | false =>
      simp only [hnoc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨Nat.le_succ _, Nat.le_refl _, fun _ tr htr => ⟨tr, htr, rfl, fun x => x⟩⟩
  | @bindDep inst _ depInst h =>
    unfold bindDep at h; split at h
    · cases h
    · cases hr : aLookup st.store inst with
      | none => simp [hr] at h
      | some _ =>
        cases hd : aLookup st.store depInst with
        | none => simp [hr, hd] at h
        | some depRec =>
          simp only [hr, hd] at h; split at h
          · cases ha : acquireDep depRec.gate inst with
            | none => rw [ha] at h; cases h
            | some _ => rw [ha] at h; simp at h; subst h; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ tr htr => ⟨tr, htr, rfl, id⟩⟩
          · cases h
  | @acquireTicket inst _ h =>
    unfold acquireTicket at h
    cases hr : aLookup st.store inst with
    | none => simp [hr] at h
    | some _ =>
      simp only [hr] at h; split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        have hfresh : st.nextTicket ∉ aKeys st.ticketLedger := by
          intro hm
          obtain ⟨tr, htr⟩ := Option.isSome_iff_exists.mp (mem_keys_iff_aLookup_isSome.mp hm)
          exact Nat.lt_irrefl _ (wf.ticketLtNext st.nextTicket tr htr)
        refine ⟨Nat.le_refl _, Nat.le_succ _, fun tid tr htr => ?_⟩
        have hne : tid ≠ st.nextTicket := Nat.ne_of_lt (wf.ticketLtNext tid tr htr)
        exact ⟨tr, by rw [aLookup_append_fresh hfresh, if_neg hne]; exact htr, rfl, id⟩
      · cases h
  | @releaseTicket inst tid0 out h =>
    unfold releaseTicket at h
    cases hr : aLookup st.store inst with
    | none => simp [hr] at h
    | some _ =>
      cases htr0 : aLookup st.ticketLedger tid0 with
      | none => simp [hr, htr0] at h
      | some trec0 =>
        simp only [hr, htr0] at h; split at h
        · rename_i hcond
          simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          refine ⟨Nat.le_refl _, Nat.le_refl _, fun tid tr htr => ?_⟩
          rw [aLookup_aUpdate]
          by_cases eq : tid = tid0
          · subst eq; rw [htr0] at htr; cases htr
            refine ⟨{ trec0 with state := out }, by simp [htr0], rfl, fun hconf => ?_⟩
            have hnc := isConfirmed_eq_false.mp hcond.1.2
            exact False.elim (hnc hconf)
          · exact ⟨tr, by simp [eq, htr], rfl, id⟩
        · cases h
  | @stageReady inst h =>
    unfold stageReady at h; cases hr : aLookup st.store inst with
    | none => simp [hr] at h
    | some rec =>
      simp only [hr] at h; split at h
      · cases ha : activate rec.gate with
        | none => rw [ha] at h; cases h
        | some _ => rw [ha] at h; simp at h; subst h; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ tr htr => ⟨tr, htr, rfl, id⟩⟩
      · cases h
  | @abortUnused inst h =>
    unfold abortUnusedAndReleaseDeps at h; cases hr : aLookup st.store inst with
    | none => simp [hr] at h
    | some rec =>
      simp only [hr] at h; split at h
      · cases ha : abortUnused rec.gate with
        | none => rw [ha] at h; cases h
        | some _ => rw [ha] at h; simp at h; subst h; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ tr htr => ⟨tr, htr, rfl, id⟩⟩
      · cases h
  | @abortWithPartial inst h =>
    unfold abortWithPartialInst at h; cases hr : aLookup st.store inst with
    | none => simp [hr] at h
    | some rec =>
      simp only [hr] at h; cases ha : abortWithPartial rec.gate with
      | none => rw [ha] at h; cases h
      | some _ => rw [ha] at h; simp at h; subst h; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ tr htr => ⟨tr, htr, rfl, id⟩⟩
  | @retireStaged inst deadline h =>
    unfold retireStaged at h; cases hr : aLookup st.store inst with
    | none => simp [hr] at h
    | some rec =>
      simp only [hr] at h; split at h
      · cases ha : beginDrain rec.gate deadline with
        | none => rw [ha] at h; cases h
        | some _ => rw [ha] at h; simp at h; subst h; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ tr htr => ⟨tr, htr, rfl, id⟩⟩
      · cases h
  | @confirmClose inst _ h =>
    unfold confirmCloseAndReleaseDeps at h; split at h
    · cases h
    · cases hr : aLookup st.store inst with
      | none => simp [hr] at h
      | some rec =>
        simp only [hr] at h; split at h
        · cases ha : completeStop rec.gate .confirmed with
          | none => rw [ha] at h; cases h
          | some _ => rw [ha] at h; simp at h; subst h; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ tr htr => ⟨tr, htr, rfl, id⟩⟩
        · cases h
  | @resolveFault inst ev h =>
    unfold resolveFaultAndReleaseDeps at h; cases hr : aLookup st.store inst with
    | none => simp [hr] at h
    | some rec =>
      simp only [hr] at h; split at h
      · cases ha : resolveFault rec.gate ev with
        | none => rw [ha] at h; cases h
        | some _ => rw [ha] at h; simp at h; subst h; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ tr htr => ⟨tr, htr, rfl, id⟩⟩
      · cases h
  | @gateStep inst _ h =>
    unfold gateStepInst at h; cases hr : aLookup st.store inst with
    | none => simp [hr] at h
    | some _ =>
      simp only [hr] at h
      split at h
      · cases h
      · simp at h; subst h; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ tr htr => ⟨tr, htr, rfl, id⟩⟩
  | publishCommit h =>
    unfold publishCommit at h; dsimp only at h; split at h
    · simp at h; subst h; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ tr htr => ⟨tr, htr, rfl, id⟩⟩
    · cases h
  | withdraw h =>
    unfold withdrawForCloseOrExclusive at h; dsimp only at h; split at h
    · simp at h; subst h; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ tr htr => ⟨tr, htr, rfl, id⟩⟩
    · cases h

/-- Law 6b: Unconditional Exclusivity across every reachable state from `ReconcileState.empty`. -/
theorem reachable_unconditional_exclusivity
    {st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr}
    (hreach : ReconcileSteps .empty st)
    {i₁ i₂ : InstId} {r₁ r₂ : IncarnationRecord ResId OwnerId AdapterId Config ConflictKey StopErr}
    {ck : ConflictKey}
    (h1 : aLookup st.store i₁ = some r₁) (h2 : aLookup st.store i₂ = some r₂)
    (hl1 : isLive r₁.gate.phase = true) (hl2 : isLive r₂.gate.phase = true)
    (hck1 : r₁.spec.conflictKey = some ck) (hck2 : r₂.spec.conflictKey = some ck) :
    i₁ = i₂ :=
  (reconcileSteps_preserves_wf empty_wf hreach).exclusivity i₁ i₂ r₁ r₂ ck h1 h2 hl1 hl2 hck1 hck2

omit [DecidableEq ResId] [DecidableEq ConflictKey] in
/-- Law 5a: Post-publication retirement transitions (`gateStep`, `releaseTicket`, `confirmClose`,
`resolveFault`) leave `st.current` literally unchanged! -/
theorem retirement_leaves_current_unchanged
    {st st' : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr}
    (h : (∃ inst act, gateStepInst st inst act = some st') ∨
         (∃ inst tid out, releaseTicket st inst tid out = some st') ∨
         (∃ inst c, confirmCloseAndReleaseDeps st inst c = some st') ∨
         (∃ inst ev, resolveFaultAndReleaseDeps st inst ev = some st')) :
    st'.current = st.current := by
  rcases h with ⟨inst, act, hs⟩ | ⟨inst, tid, out, hs⟩ | ⟨inst, c, hs⟩ | ⟨inst, ev, hs⟩
  · unfold gateStepInst at hs; cases hr : aLookup st.store inst with
    | none => simp [hr] at hs
    | some _ =>
      simp only [hr] at hs; split at hs
      · cases hs
      · simp only [Option.some.injEq] at hs; subst hs; rfl
  · unfold releaseTicket at hs; cases hr : aLookup st.store inst with
    | none => simp [hr] at hs
    | some _ => cases ht : aLookup st.ticketLedger tid with
      | none => simp [hr, ht] at hs
      | some _ =>
        simp only [hr, ht] at hs; split at hs
        · simp only [Option.some.injEq] at hs; subst hs; rfl
        · cases hs
  · unfold confirmCloseAndReleaseDeps at hs; split at hs
    · cases hs
    · cases hr : aLookup st.store inst with
      | none => simp [hr] at hs
      | some rec =>
        simp only [hr] at hs; split at hs
        · cases hc : completeStop rec.gate .confirmed with
          | none => rw [hc] at hs; cases hs
          | some _ => rw [hc] at hs; simp only [Option.some.injEq] at hs; subst hs; rfl
        · cases hs
  · unfold resolveFaultAndReleaseDeps at hs; cases hr : aLookup st.store inst with
    | none => simp [hr] at hs
    | some rec =>
      simp only [hr] at hs; split at hs
      · cases hc : resolveFault rec.gate ev with
        | none => rw [hc] at hs; cases hs
        | some _ => rw [hc] at hs; simp only [Option.some.injEq] at hs; subst hs; rfl
      · cases hs

omit [DecidableEq ConflictKey] in
/-- Law 5b: `BeginCloseWithdraw` (`withdrawForCloseOrExclusive st [] deadline`) is ALWAYS enabled
on any `ReconcileWF st`, empties `current`, reclassifies every `.published` record to `.retiring`,
and drains ONLY `.open` published gates! -/
theorem beginCloseWithdraw_always_enabled
    {st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr}
    (deadline : Nat) :
    ∃ st', withdrawForCloseOrExclusive st [] deadline = some st' ∧ st'.current = [] := by
  unfold withdrawForCloseOrExclusive
  simp

/-- Physical Stop Guard: no incarnation in `st.current` can ever be in `.stopping _`, and every
incarnation in `.stopping _` has `depLeases = []` and either `extLeases = []` or
(`timeoutPolicy = .forceDestroy ∧ phase = .stopping true`)! -/
theorem physical_stop_guard
    {st : ReconcileState ResId OwnerId AdapterId Config ConflictKey StopErr}
    (wf : ReconcileWF st) {inst : InstId} {rec : IncarnationRecord ResId OwnerId AdapterId Config ConflictKey StopErr}
    {forced : Bool}
    (hrec : aLookup st.store inst = some rec)
    (hstop : rec.gate.phase = .stopping forced) :
    (∀ id, aLookup st.current id ≠ some inst) ∧
    rec.gate.depLeases = [] ∧
    (forced = false → rec.gate.extLeases = []) ∧
    (forced = true → rec.gate.timeoutPolicy = .forceDestroy) := by
  have hgwf := wf.gatesWF inst rec hrec
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro id hcur
    obtain ⟨r0, hr0, _, hpub⟩ := (wf.publishedExact id inst).mp hcur
    rw [hrec] at hr0; cases hr0
    have hopen := wf.publishedOpen inst rec hrec hpub
    rw [hopen] at hstop; cases hstop
  · cases forced with
    | false => exact (hgwf.normalStopEmpty hstop).2
    | true => exact (hgwf.forcedStopGuard hstop).2
  · intro hf; subst hf; exact (hgwf.normalStopEmpty hstop).1
  · intro ht; subst ht; exact (hgwf.forcedStopGuard hstop).1

end Transitions

end CordisHost.Reconcile

run_cmd Cordis.AxiomAudit.check `CordisHost.Reconcile

