import CordisHost.Slot
import CordisHost.Compiler
import Cordis.AxiomAudit

/-! Staged installer probes. Lists of keys represent finite sets by membership.
The input is the normalized graph and reservations of one speculative branch. -/
namespace CordisHost.Probe

open CordisHost.Compiler (ProbeNode)
open CordisHost.Slot

variable {Key Id Val : Type}

structure Rule (Key : Type) where
  reqs : List Key
  provs : List Key
  deriving DecidableEq, Repr

structure Installer (Key : Type) where
  reqs : List Key
  oldOwned : List Key
  deriving DecidableEq, Repr

structure Prefix (Key : Type) where
  allNodes : List (ProbeNode Key)
  activeInProbe : List Key
  supplied : List Key
  externalReserved : List Key
  completedOmitted : List Key
  remaining : List (Installer Key)
  deriving DecidableEq, Repr

def covers [DecidableEq Key] (known required : List Key) : Bool :=
  required.all (fun k => decide (k ∈ known))

@[simp] theorem covers_iff [DecidableEq Key] {known required : List Key} :
    covers known required = true ↔ ∀ k ∈ required, k ∈ known := by simp [covers]

/-- Each enabled rule can be discharged permanently since facts only grow. -/
private def saturate [DecidableEq Key] : Nat → List Key → List (Rule Key) → List Key
  | 0, known, _ => known
  | fuel + 1, known, rules =>
    match rules.find? (fun r => covers known r.reqs) with
    | none => known
    | some r => saturate fuel (r.provs.foldr (fun k acc => acc.insert k) known) (rules.erase r)

def hornClosure [DecidableEq Key] (seeds : List Key) (rules : List (Rule Key)) : List Key :=
  saturate rules.length seeds rules

def Closed (rules : List (Rule Key)) (P : Key → Prop) : Prop :=
  ∀ r ∈ rules, (∀ k ∈ r.reqs, P k) → ∀ k ∈ r.provs, P k

structure LeastClosure (seeds : List Key) (rules : List (Rule Key)) (out : List Key) : Prop where
  seed : ∀ k ∈ seeds, k ∈ out
  closed : Closed rules (· ∈ out)
  least : ∀ P : Key → Prop, (∀ k ∈ seeds, P k) → Closed rules P → ∀ k ∈ out, P k

private theorem mem_added [DecidableEq Key] {k : Key} (xs s : List Key) :
    k ∈ xs.foldr (fun x acc => acc.insert x) s ↔ k ∈ xs ∨ k ∈ s := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, or_assoc]

private theorem saturate_spec [DecidableEq Key] (fuel : Nat) (s : List Key) (rs : List (Rule Key))
    (enough : rs.length ≤ fuel) : LeastClosure s rs (saturate fuel s rs) := by
  induction fuel generalizing s rs with
  | zero =>
    have : rs = [] := List.length_eq_zero_iff.mp (by omega)
    subst rs
    refine ⟨fun _ h => h, ?_, fun _ hs _ => hs⟩
    intro r hr; cases hr
  | succ fuel ih =>
    simp only [saturate]
    cases choice : rs.find? (fun r => covers s r.reqs) with
    | none =>
      refine ⟨fun _ h => h, ?_, fun _ hs _ => hs⟩
      intro r hr ready
      exact False.elim (List.find?_eq_none.mp choice r hr (covers_iff.mpr ready))
    | some r =>
      have member := List.mem_of_find?_eq_some choice
      have enabled : covers s r.reqs = true := List.find?_some (p := fun t : Rule Key => covers s t.reqs) choice
      have ready := covers_iff.mp enabled
      have smaller : (rs.erase r).length ≤ fuel := by
        rw [List.length_erase_of_mem member]; omega
      have step := ih (r.provs.foldr (fun k acc => acc.insert k) s) (rs.erase r) smaller
      refine ⟨fun k hk => step.seed k ((mem_added ..).mpr (.inr hk)), ?_, ?_⟩
      · intro other ho hreq k hk
        by_cases eq : other = r
        · subst other; exact step.seed k ((mem_added ..).mpr (.inl hk))
        · exact step.closed other ((List.mem_erase_of_ne eq).mpr ho) hreq k hk
      · intro P hs hc
        apply step.least P
        · intro k hk
          rcases (mem_added ..).mp hk with hp | old
          · exact hc r member (fun x hx => hs x (ready x hx)) k hp
          · exact hs k old
        · exact fun other ho => hc other (List.mem_of_mem_erase ho)

theorem hornClosure_least [DecidableEq Key] (seeds : List Key) (rules : List (Rule Key)) :
    LeastClosure seeds rules (hornClosure seeds rules) := saturate_spec _ _ _ (Nat.le_refl _)

def Prefix.observed (p : Prefix Key) := p.allNodes.flatMap (·.reqs)
def Prefix.remainingOld (p : Prefix Key) := p.remaining.flatMap (·.oldOwned)

def potentialNew [DecidableEq Key] (p : Prefix Key) : List Key :=
  p.observed.filter fun k => decide (k ∉ p.activeInProbe ∧ k ∉ p.supplied ∧
    k ∉ p.externalReserved ∧ k ∉ p.completedOmitted ∧ k ∉ p.remainingOld)

def installerRule [DecidableEq Key] (p : Prefix Key) (i : Installer Key) : Rule Key :=
  ⟨i.reqs, i.oldOwned.filter (fun k => decide (k ∉ p.supplied ∧ k ∉ i.reqs)) ++
    (potentialNew p).filter (fun k => decide (k ∉ i.reqs))⟩

def nodeRule (n : ProbeNode Key) : Rule Key := ⟨n.reqs, n.provs⟩

def Prefix.rules [DecidableEq Key] (p : Prefix Key) :=
  p.allNodes.map nodeRule ++ p.remaining.map (installerRule p)

def Prefix.reachable [DecidableEq Key] (p : Prefix Key) := hornClosure p.activeInProbe p.rules

/-- An unseeded group stays unavailable if each rule producing a group member needs
another group member. This includes every alternative producer and installer rule. -/
theorem closed_cycle_unreachable [DecidableEq Key] (p : Prefix Key) (group : Key → Prop)
    (unseeded : ∀ k ∈ p.activeInProbe, ¬ group k)
    (noEntrance : ∀ r ∈ p.rules, ∀ k ∈ r.provs, group k → ∃ q ∈ r.reqs, group q) :
    ∀ k ∈ p.reachable, ¬ group k := by
  apply (hornClosure_least _ _).least _ unseeded
  intro r hr safe k hk member
  obtain ⟨q, hq, inGroup⟩ := noEntrance r hr k hk member
  exact safe q hq inGroup

/-- Facts derivable without firing a rule that enters the specified class.
Any first entry into the class must already be enabled from these facts. -/
def independentReachable [DecidableEq Key] (p : Prefix Key) (group : Key → Bool) : List Key :=
  hornClosure p.activeInProbe (p.rules.filter fun r => !(r.provs.any group))

/-- Exact immunity also covers incoming producers whose own requirements are
unavailable. Classifying every incoming edge as a seed would lose this case. -/
theorem cycle_immunity_iff [DecidableEq Key] (p : Prefix Key) (group : Key → Bool) :
    (∀ k ∈ p.reachable, group k = false) ↔
      (∀ k ∈ p.activeInProbe, group k = false) ∧
      ∀ r ∈ p.rules, r.provs.any group = true → covers (independentReachable p group) r.reqs = false := by
  let independent := p.rules.filter fun r => !(r.provs.any group)
  have outside := hornClosure_least p.activeInProbe independent
  have full := hornClosure_least p.activeInProbe p.rules
  have inside : ∀ k ∈ independentReachable p group, k ∈ p.reachable :=
    outside.least (· ∈ p.reachable) full.seed (fun r hr => full.closed r (List.mem_filter.mp hr).1)
  constructor
  · intro absent
    refine ⟨fun k hk => absent k (full.seed k hk), ?_⟩
    intro r hr enters
    apply Bool.eq_false_iff.mpr
    intro enabled
    obtain ⟨k, hk, member⟩ := List.any_eq_true.mp enters
    have reached := full.closed r hr (fun q hq => inside q (covers_iff.mp enabled q hq)) k hk
    simp [absent k reached] at member
  · rintro ⟨noSeeds, noEntry⟩
    have safe : ∀ k ∈ independentReachable p group, group k = false := by
      apply outside.least _ noSeeds
      intro r hr _ k hk
      have excluded : r.provs.any group = false := by simpa [independent] using (List.mem_filter.mp hr).2
      exact Bool.eq_false_iff.mpr (List.any_eq_false.mp excluded k hk)
    have within : ∀ k ∈ p.reachable, k ∈ independentReachable p group := by
      apply full.least _ outside.seed
      intro r hr ready k hk
      cases enters : r.provs.any group with
      | false => exact outside.closed r (List.mem_filter.mpr ⟨hr, by simp [enters]⟩) ready k hk
      | true =>
        have blocked := noEntry r hr enters
        have enabled : covers (independentReachable p group) r.reqs = true := covers_iff.mpr ready
        rw [enabled] at blocked
        contradiction
    exact fun k hk => safe k (within k hk)

/-- Each remaining installer is identified by its position, even when two owners
have the same requirements. Requirements are compared by set membership. -/
structure LegalDeclarations (p : Prefix Key) (decls : Fin p.remaining.length → List Key) : Prop where
  parentRepresented : ∀ i : Fin p.remaining.length, ∃ n ∈ p.allNodes,
    ∀ k, k ∈ n.reqs ↔ k ∈ p.remaining[i].reqs
  noDuplicate : ∀ i, (decls i).Nodup
  admissible : ∀ i k, k ∈ decls i → k ∉ p.supplied ∧ k ∉ p.externalReserved ∧
    k ∉ p.completedOmitted ∧ k ∉ p.remaining[i].reqs ∧
    (k ∈ p.remaining[i].oldOwned ∨ k ∉ p.remainingOld)
  exclusive : ∀ i j k, k ∈ decls i → k ∈ decls j → i = j

/-- Concrete activation derivations use the declarations the installers actually
made. Unobserved fresh keys are allowed. An install child's parent must be ready. -/
inductive Available (p : Prefix Key) (decls : Fin p.remaining.length → List Key) : Key → Prop
  | seed {k} : k ∈ p.activeInProbe → Available p decls k
  | node (n : ProbeNode Key) (member : n ∈ p.allNodes)
      (ready : ∀ k ∈ n.reqs, Available p decls k) {k} : k ∈ n.provs → Available p decls k
  | installed (i : Fin p.remaining.length) (ready : ∀ k ∈ p.remaining[i].reqs, Available p decls k)
      {k} : k ∈ decls i → Available p decls k

theorem completion_observed_covered [DecidableEq Key] {p : Prefix Key} {decls}
    (legal : LegalDeclarations p decls) {k} (active : Available p decls k) :
    k ∈ p.observed → k ∈ p.reachable := by
  have closure := hornClosure_least p.activeInProbe p.rules
  induction active with
  | seed hs => exact fun _ => closure.seed _ hs
  | node n hn _ hp ih =>
    intro _
    apply closure.closed (nodeRule n) (List.mem_append_left _ (List.mem_map.mpr ⟨n, hn, rfl⟩)) _ _ hp
    exact fun x hx => ih x hx (List.mem_flatMap.mpr ⟨n, hn, hx⟩)
  | @installed i _ k hk ih =>
    intro observed
    by_cases seeded : k ∈ p.activeInProbe
    · exact closure.seed _ seeded
    obtain ⟨n, hn, eq⟩ := legal.parentRepresented i
    obtain ⟨hs, he, ho, hreq, own | fresh⟩ := legal.admissible i k hk
    all_goals
      apply closure.closed (installerRule p p.remaining[i])
        (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.getElem_mem .., rfl⟩))
        (fun x hx => ih x hx (List.mem_flatMap.mpr ⟨n, hn, (eq x).mpr hx⟩))
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨own, decide_eq_true ⟨hs, hreq⟩⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨observed, by simp [seeded, hs, he, ho, fresh]⟩, decide_eq_true hreq⟩)

theorem completion_requirements_covered [DecidableEq Key] {p : Prefix Key} {decls}
    (legal : LegalDeclarations p decls) {n : ProbeNode Key} (hn : n ∈ p.allNodes)
    (ready : ∀ k ∈ n.reqs, Available p decls k) : covers p.reachable n.reqs = true :=
  covers_iff.mpr fun k hk => completion_observed_covered legal (ready k hk)
    (List.mem_flatMap.mpr ⟨n, hn, hk⟩)

private def minimumRank : List Rank → Option Rank
  | [] => none
  | r :: rs => some (match minimumRank rs with
    | none => r
    | some q => if rankLt r q then r else q)

private theorem minimumRank_spec (rs : List Rank) :
    match minimumRank rs with
    | none => rs = []
    | some m => m ∈ rs ∧ ∀ r ∈ rs, r = m ∨ rankLt m r = true := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [minimumRank]
    cases h : minimumRank rs with
    | none =>
      rw [h] at ih; subst rs; simp
    | some m =>
      rw [h] at ih
      obtain ⟨hm, least⟩ := ih
      by_cases lt : rankLt r m = true
      · simp only [if_pos lt]
        refine ⟨.head _, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | tail
        · exact .inl rfl
        · rcases least x tail with rfl | hmx
          · exact .inr lt
          · exact .inr (rankLt_trans lt hmx)
      · simp only [if_neg lt]
        refine ⟨.tail _ hm, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | tail
        · by_cases eq : x = m
          · exact .inl eq
          · exact .inr ((rankLt_total eq).resolve_left lt)
        · exact least x tail

private def pendingNodes [DecidableEq Key] (p : Prefix Key) : List (ProbeNode Key) :=
  let reachable := p.reachable
  p.allNodes.filter fun n => covers reachable n.reqs && !covers p.activeInProbe n.reqs

private def ranksOn [DecidableEq Key] (nodes : List (ProbeNode Key)) (target : Key) : List Rank :=
  (nodes.filter fun n => decide (target ∈ n.targets)).map (·.rank)

def candidateRanks [DecidableEq Key] (p : Prefix Key) (target : Key) : List Rank :=
  ranksOn (pendingNodes p) target

/-- Construct the lookup once for this prefix. All target queries share its
Horn closure and list of newly reachable fibers. -/
def deferredMinRanks [DecidableEq Key] (p : Prefix Key) : Key → Option Rank :=
  let nodes := pendingNodes p
  fun target => minimumRank (ranksOn nodes target)

/-- Finite key/rank entries for serializing a whole probe result. -/
def deferredRankEntries [DecidableEq Key] (p : Prefix Key) : List (Key × Rank) :=
  let nodes := pendingNodes p
  let targets := (nodes.flatMap (·.targets)).foldr (fun k keys => keys.insert k) []
  targets.filterMap fun k =>
    (minimumRank (ranksOn nodes k)).map fun m => (k, m)

def Candidate [DecidableEq Key] (p : Prefix Key) (target : Key) (n : ProbeNode Key) : Prop :=
  n ∈ p.allNodes ∧ covers p.reachable n.reqs = true ∧
    covers p.activeInProbe n.reqs = false ∧ target ∈ n.targets

private theorem mem_candidateRanks [DecidableEq Key] {p : Prefix Key} {k r} :
    r ∈ candidateRanks p k ↔ ∃ n, Candidate p k n ∧ n.rank = r := by
  simp [candidateRanks, ranksOn, pendingNodes, Candidate, and_assoc, and_comm, and_left_comm]

theorem deferred_rank_minimum [DecidableEq Key] {p : Prefix Key} {k m}
    (found : deferredMinRanks p k = some m) :
    (∃ n, Candidate p k n ∧ n.rank = m) ∧
      ∀ n, Candidate p k n → n.rank = m ∨ rankLt m n.rank = true := by
  have spec := minimumRank_spec (candidateRanks p k)
  change minimumRank (candidateRanks p k) = some m at found
  rw [found] at spec
  exact ⟨mem_candidateRanks.mp spec.1, fun n hn =>
    spec.2 _ (mem_candidateRanks.mpr ⟨n, hn, rfl⟩)⟩

theorem deferredRankEntries_iff [DecidableEq Key] {p : Prefix Key} {k m} :
    (k, m) ∈ deferredRankEntries p ↔ deferredMinRanks p k = some m := by
  constructor
  · intro entry
    obtain ⟨t, _, present⟩ := List.mem_filterMap.mp entry
    obtain ⟨r, hr, pair⟩ := Option.map_eq_some_iff.mp present
    cases pair
    exact hr
  · intro found
    obtain ⟨⟨n, hn, _⟩, _⟩ := deferred_rank_minimum found
    apply List.mem_filterMap.mpr
    refine ⟨k, ?_, ?_⟩
    · apply (mem_added _ []).mpr
      apply Or.inl
      exact List.mem_flatMap.mpr ⟨n, List.mem_filter.mpr ⟨hn.1, by simp [hn.2.1, hn.2.2.1]⟩, hn.2.2.2⟩
    · change (deferredMinRanks p k).map (fun r => (k, r)) = some (k, m)
      simp [found]

theorem rank_dominance_exact [DecidableEq Key] (p : Prefix Key) (k : Key) (err : Rank) :
    (deferredMinRanks p k).any (fun m => rankLt m err) = true ↔
      ∃ n, Candidate p k n ∧ rankLt n.rank err = true := by
  cases h : deferredMinRanks p k with
  | none =>
    have spec := minimumRank_spec (candidateRanks p k)
    change minimumRank (candidateRanks p k) = none at h
    rw [h] at spec
    simp only [Option.any_none, Bool.false_eq_true, false_iff]
    rintro ⟨n, hn, _⟩
    have member := mem_candidateRanks.mpr ⟨n, hn, rfl⟩
    rw [spec] at member
    exact List.not_mem_nil member
  | some m =>
    obtain ⟨⟨n, hn, rank⟩, least⟩ := deferred_rank_minimum h
    constructor
    · intro lt; exact ⟨n, hn, rank ▸ lt⟩
    · rintro ⟨x, hx, lt⟩
      rcases least x hx with eq | smaller
      · exact eq ▸ lt
      · exact rankLt_trans smaller lt

theorem no_earlier_candidate_rejects [DecidableEq Key] (p : Prefix Key) (k : Key) (err : Rank)
    (late : ∀ n, Candidate p k n → rankLt n.rank err = false) :
    (deferredMinRanks p k).any (fun m => rankLt m err) = false := by
  apply Bool.eq_false_iff.mpr
  intro allowed
  obtain ⟨n, hn, earlier⟩ := (rank_dominance_exact p k err).mp allowed
  simp [late n hn] at earlier

theorem cycle_cannot_defer [DecidableEq Key] {p : Prefix Key} {group : Key → Prop}
    (unseeded : ∀ k ∈ p.activeInProbe, ¬ group k)
    (closed : ∀ r ∈ p.rules, ∀ k ∈ r.provs, group k → ∃ q ∈ r.reqs, group q)
    {n : ProbeNode Key} {q : Key} (req : q ∈ n.reqs) (blocked : group q) (target : Key) :
    ¬ Candidate p target n := fun candidate =>
  closed_cycle_unreachable p group unseeded closed q (covers_iff.mp candidate.2.1 q req) blocked

private theorem apply_error_rank {opts : Options Val} {v} {l : Layer Id Val} {kind rank}
    (h : applyLayer opts v l = .err kind rank) : rank = some l.rank := by
  unfold applyLayer at h
  split at h <;> repeat first | split at h | contradiction | (injection h; subst_vars; rfl)
  dsimp only at h
  split at h <;> cases h <;> rfl

/-- Every ordered-fold error identifies an actual first failing layer. -/
private theorem error_member {opts : Options Val} {v : Val} {ls : List (Layer Id Val)} {kind rank}
    (h : evalOrdered opts v ls = .err kind rank) :
    ∃ l ∈ ls, rank = some l.rank := by
  induction ls generalizing opts v with
  | nil => cases h
  | cons l ls ih =>
    simp only [evalOrdered] at h
    cases step : applyLayer opts v l with
    | ok u next =>
      rw [step] at h
      obtain ⟨x, hx, eq⟩ := ih h
      exact ⟨x, .tail _ hx, eq⟩
    | err e r =>
      rw [step] at h; cases h
      exact ⟨l, .head _, apply_error_rank step⟩

private theorem sorted_head {x y : Layer Id Val} {xs : List (Layer Id Val)}
    (hs : StrictlySorted (x :: xs)) (hy : y ∈ xs) : rankLt x.rank y.rank = true := by
  induction xs generalizing x with
  | nil => cases hy
  | cons z zs ih =>
    rcases List.mem_cons.mp hy with rfl | hz
    · exact hs.1
    · exact rankLt_trans hs.1 (ih hs.2 hz)

private theorem later_insert_preserves_error {opts : Options Val} {v : Val}
    {xs : List (Layer Id Val)} {kind r} (l : Layer Id Val) (later : rankLt r l.rank = true)
    (hs : StrictlySorted xs) (err : evalOrdered opts v xs = .err kind (some r)) :
    evalOrdered opts v (insertSorted l xs) = .err kind (some r) := by
  induction xs generalizing opts v with
  | nil => cases err
  | cons x xs ih =>
    obtain ⟨y, hy, eq⟩ := error_member err
    have yr := Option.some.inj eq
    have headBefore : rankLt x.rank l.rank = true := by
      rcases List.mem_cons.mp hy with rfl | h
      · exact yr ▸ later
      · exact rankLt_trans (sorted_head hs h) (yr ▸ later)
    simp only [insertSorted, rankLt_asymm headBefore, Bool.false_eq_true, if_false, evalOrdered]
    simp only [evalOrdered] at err
    cases step : applyLayer opts v x with
    | err _ _ => simpa only [step] using err
    | ok _ _ =>
      have tailSorted : StrictlySorted xs := by cases xs with | nil => trivial | cons _ _ => exact hs.2
      exact ih tailSorted (by simpa only [step] using err)

private theorem later_additions_preserve_error {opts : Options Val} {v : Val}
    (extra old : List (Layer Id Val)) {kind r} (distinct : DistinctRanks (extra ++ old))
    (later : ∀ l ∈ extra, rankLt r l.rank = true)
    (err : evalOrdered opts v (sortLayers old) = .err kind (some r)) :
    evalOrdered opts v (sortLayers (extra ++ old)) = .err kind (some r) := by
  induction extra with
  | nil => exact err
  | cons l ls ih =>
    have hd : DistinctRanks (ls ++ old) := distinct.tail
    exact later_insert_preserves_error l (later _ (.head _)) (sortLayers_sorted hd)
      (ih hd (fun x hx => later x (.tail _ hx)))

/-- Fixed base, options and old layers. A successful completion of a failed slot
must have inserted a layer strictly before the observed failure. This is derived
from the Slot fold, independently of the reachability approximation. -/
theorem repairing_layer_is_earlier {s : Slot Id Val} (wf : SlotWF s)
    {kind rank} (err : slotResult s = .err kind rank) (extra : List (Layer Id Val))
    (distinct : DistinctRanks (extra ++ s.layers)) {out eff}
    (success : recomputeSlot s.base s.options (extra ++ s.layers) = .ok out eff) :
    ∃ r, rank = some r ∧ ∃ l ∈ extra, rankLt l.rank r = true := by
  rw [slotResult_eq_recompute wf] at err
  cases locked : s.options.unmodifiable with
  | true =>
    cases empty : (extra ++ s.layers) with
    | nil =>
      obtain ⟨_, h⟩ := List.append_eq_nil_iff.mp empty
      simp [recomputeSlot, h, wf.baseAccepted, sortLayers, evalOrdered] at err
    | cons x xs => simp [recomputeSlot, locked, empty] at success
  | false =>
    simp only [recomputeSlot, locked, Bool.false_and, Bool.false_eq_true, if_false,
      wf.baseAccepted, Bool.not_true] at err success
    obtain ⟨failed, member, rfl⟩ := error_member err
    refine ⟨failed.rank, rfl, ?_⟩
    apply Classical.byContradiction
    intro noEarlier
    have later (l) (hl : l ∈ extra) : rankLt failed.rank l.rank = true := by
      have different := (List.pairwise_append.mp distinct).2.2 l hl failed (mem_sortLayers.mp member)
      exact (rankLt_total different).resolve_left (fun h => noEarlier ⟨l, hl, h⟩)
    have persists := later_additions_preserve_error extra s.layers distinct later err
    rw [success] at persists; cases persists

def allowsError (minimum : Option Rank) (result : EvalResult Val) : Bool :=
  match result with
  | .ok .. => true
  | .err _ none => false
  | .err _ (some r) => minimum.any (fun m => rankLt m r)

/-- The caller supplies the active table entries of this probe cut. Empty rank
means an unranked error and is always rejected. -/
def checkSlotErrors [DecidableEq Key] (p : Prefix Key) (active : List (Key × Slot Id Val)) : Bool :=
  let minimum := deferredMinRanks p
  active.all fun (k, s) => allowsError (minimum k) (slotResult s)

structure SlotExtension (Key Id Val : Type) where
  target : Key
  before : Slot Id Val
  additional : List (Layer Id Val)

/-- A completed activation cut has emitted the layers of all its ready nodes.
Each additional layer has a compiler target and rank, and the fixed prefix's
base, options and layers survive into the successful final replay. -/
structure SuccessfulExtension [DecidableEq Key] (p : Prefix Key) (decls : Fin p.remaining.length → List Key)
    (e : SlotExtension Key Id Val) : Prop where
  beforeWF : SlotWF e.before
  uniqueRanks : DistinctRanks (e.additional ++ e.before.layers)
  settled : ∀ n ∈ p.allNodes, e.target ∈ n.targets → covers p.activeInProbe n.reqs = true →
    ∃ old ∈ e.before.layers, old.rank = n.rank
  origin : ∀ l ∈ e.additional, ∃ n ∈ p.allNodes, e.target ∈ n.targets ∧ n.rank = l.rank ∧
    (∀ k ∈ n.reqs, Available p decls k)
  finalOK : ∃ v opts, recomputeSlot e.before.base e.before.options
    (e.additional ++ e.before.layers) = .ok v opts

/-- A new rank cannot already have been installed at the saturated cut. -/
theorem newly_active_missing [DecidableEq Key] {p : Prefix Key} {decls} {e : SlotExtension Key Id Val}
    (valid : SuccessfulExtension p decls e) {l n} (added : l ∈ e.additional)
    (modeled : n ∈ p.allNodes) (target : e.target ∈ n.targets) (rank : n.rank = l.rank) :
    covers p.activeInProbe n.reqs = false := by
  apply Bool.eq_false_iff.mpr
  intro ready
  obtain ⟨old, member, oldRank⟩ := valid.settled n modeled target ready
  have different := (List.pairwise_append.mp valid.uniqueRanks).2.2 l added old member
  exact different (rank.symm.trans oldRank.symm)

theorem zero_false_rejections [DecidableEq Key] {p : Prefix Key} {decls}
    (legal : LegalDeclarations p decls) (slots : List (SlotExtension Key Id Val))
    (valid : ∀ e ∈ slots, SuccessfulExtension p decls e) :
    checkSlotErrors p (slots.map fun e => (e.target, e.before)) = true := by
  apply List.all_eq_true.mpr
  intro pair member
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp member
  have ok := valid e he
  cases er : slotResult e.before with
  | ok v opts => simp [er, allowsError]
  | err kind rank =>
    obtain ⟨_, _, finalOK⟩ := ok.finalOK
    obtain ⟨r, rfl, l, hl, lower⟩ := repairing_layer_is_earlier ok.beforeWF er e.additional ok.uniqueRanks finalOK
    obtain ⟨n, hn, target, eq, ready⟩ := ok.origin l hl
    have missing := newly_active_missing ok hl hn target eq
    simp only [er, allowsError]
    exact (rank_dominance_exact p e.target r).mpr
      ⟨n, ⟨hn, completion_requirements_covered legal hn ready, missing, target⟩, eq ▸ lower⟩

/-- One mandatory probe on the accepted branch of a declaration script. A caught
registrar rejection and its retry are distinguished by the caller's reply script. -/
structure Checkpoint (Key Id Val : Type) where
  prefixState : Prefix Key
  slots : List (SlotExtension Key Id Val)

def Checkpoint.check [DecidableEq Key] (c : Checkpoint Key Id Val) : Bool :=
  checkSlotErrors c.prefixState (c.slots.map fun e => (e.target, e.before))

/-- The accepted payload can include base and option identities. A caught
rejection remains in the transcript and contributes no declaration. -/
inductive RegistrarReply (Handle Key Spec Failure : Type) where
  | registered (owner : Handle) (name : Key) (declaration : Spec)
  | rejected (owner : Handle) (name : Key) (reason : Failure)
  deriving Repr, DecidableEq

/-- The first unconsumed registrar call and the owners still running at this
checkpoint refer to one fixed script shared by all checkpoints. -/
structure ScriptCut (Handle Key Id Val : Type) where
  checkpoint : Checkpoint Key Id Val
  nextCall : Nat
  ownerAt : Fin checkpoint.prefixState.remaining.length → Handle

def suffixDeclarations {Handle Spec Failure : Type} [DecidableEq Handle]
    (script : List (RegistrarReply Handle Key Spec Failure)) (nextCall : Nat) (owner : Handle) : List Key :=
  (script.drop nextCall).filterMap fun
    | .registered h k _ => if h = owner then some k else none
    | .rejected .. => none

def ScriptCut.CompletesWith {Handle Spec Failure : Type} [DecidableEq Handle] [DecidableEq Key]
    (c : ScriptCut Handle Key Id Val) (script : List (RegistrarReply Handle Key Spec Failure)) : Prop :=
  let p := c.checkpoint.prefixState
  let decls := fun i => suffixDeclarations script c.nextCall (c.ownerAt i)
  c.nextCall ≤ script.length ∧ LegalDeclarations p decls ∧
    ∀ e ∈ c.checkpoint.slots, SuccessfulExtension p decls e

/-- The final publication function includes the ordinary non-probe validation.
It takes the registrar replies of this replay, including any caught rejections. -/
def replayReload [DecidableEq Key] {Reply Published : Type} (points : List (Checkpoint Key Id Val))
    (replies : List Reply) (publish : List Reply → Option Published) : Option Published :=
  if points.all Checkpoint.check then publish replies else none

theorem unchanged_reload_succeeds [DecidableEq Key] {Handle Spec Failure Published : Type} [DecidableEq Handle]
    (cuts : List (ScriptCut Handle Key Id Val)) {recorded actual : List (RegistrarReply Handle Key Spec Failure)}
    (completes : ∀ c ∈ cuts, c.CompletesWith recorded) (sameReplies : actual = recorded)
    (publish : List (RegistrarReply Handle Key Spec Failure) → Option Published)
    {prior} (previouslySuccessful : publish recorded = some prior) :
    (cuts.map ScriptCut.checkpoint).all Checkpoint.check = true ∧
      replayReload (cuts.map ScriptCut.checkpoint) actual publish = some prior := by
  have passes : (cuts.map ScriptCut.checkpoint).all Checkpoint.check = true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨cut, inScript, rfl⟩ := List.mem_map.mp hc
    obtain ⟨_, legal, valid⟩ := completes cut inScript
    exact zero_false_rejections legal cut.checkpoint.slots valid
  exact ⟨passes, by simp [replayReload, passes, sameReplies, previouslySuccessful]⟩

end CordisHost.Probe

run_cmd Cordis.AxiomAudit.check `CordisHost.Probe
