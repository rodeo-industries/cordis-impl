import CordisHost.Slot
import CordisHost.Compiler
import Cordis.FiniteOrder
import Cordis.AxiomAudit

/-! Registry lifecycle at the publication boundary. Finite lists represent the
key sets and live handle map. A resident owned child and its handle declaration
carry the same logical owner. -/
namespace CordisHost.Lifecycle

open CordisHost.Compiler
open Cordis.FiniteOrder (Chain Acyclic)

variable {Key Handle Actor : Type}

/-! The sibling cycle check and cascade both search finite directed graphs.
The pending list is a depth-first stack. Each visited vertex leaves the white
set permanently. The fuel covers each possible first visit once. -/

private def visit [DecidableEq Actor] (next : Actor → List Actor) :
    Nat → List Actor → List Actor → List Actor
  | 0, _, _ => []
  | fuel + 1, white, pending =>
    match pending.find? (fun a => decide (a ∈ white)) with
    | none => []
    | some a => a :: visit next fuel (white.filter (· != a)) (next a ++ pending)

private structure VisitSpec (next : Actor → List Actor) (white pending out : List Actor) : Prop where
  within : ∀ a ∈ out, a ∈ white
  once : out.Nodup
  seeds : ∀ a ∈ pending, a ∈ white → a ∈ out
  closed : ∀ a ∈ out, ∀ b ∈ next a, b ∈ white → b ∈ out
  least : ∀ P : Actor → Prop, (∀ a ∈ pending, a ∈ white → P a) →
    (∀ a, P a → ∀ b ∈ next a, b ∈ white → P b) → ∀ a ∈ out, P a

private theorem visit_spec [DecidableEq Actor] (next : Actor → List Actor) (fuel : Nat)
    (white pending : List Actor) (enough : white.length ≤ fuel) :
    VisitSpec next white pending (visit next fuel white pending) := by
  induction fuel generalizing white pending with
  | zero =>
    have : white = [] := List.length_eq_zero_iff.mp (by omega)
    subst white
    constructor
    · intro _ h; cases h
    · exact .nil
    · intro _ _ h; cases h
    · intro _ h; cases h
    · intro _ _ _ _ h; cases h
  | succ fuel ih =>
    simp only [visit]
    cases h : pending.find? (fun a => decide (a ∈ white)) with
    | none =>
      constructor
      · intro _ hx; cases hx
      · exact .nil
      · intro a hp hw
        exact False.elim (List.find?_eq_none.mp h a hp (decide_eq_true hw))
      · intro _ hx; cases hx
      · intro _ _ _ _ hx; cases hx
    | some a =>
      have hp := List.mem_of_find?_eq_some h
      have enabled := List.find?_some (p := fun x => decide (x ∈ white)) h
      have hw : a ∈ white := of_decide_eq_true enabled
      have smaller : (white.filter (· != a)).length < white.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨a, hw, by simp⟩
      have tail := ih (white.filter (· != a)) (next a ++ pending) (by omega)
      have keep {x} (mem : x ∈ white) (ne : x ≠ a) : x ∈ white.filter (· != a) := by simp [mem, ne]
      have retained {x} (hx : x ∈ visit next fuel (white.filter (· != a)) (next a ++ pending)) :
          x ∈ white ∧ x ≠ a := by simpa using tail.within x hx
      constructor
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | ht
        · exact hw
        · exact (retained ht).1
      · exact List.nodup_cons.mpr ⟨fun ht => (retained ht).2 rfl, tail.once⟩
      · intro x hx hxw
        by_cases eq : x = a
        · exact List.mem_cons.mpr (.inl eq)
        · exact .tail _ (tail.seeds x (List.mem_append_right _ hx) (keep hxw eq))
      · intro x hx y hy hyw
        by_cases eq : y = a
        · exact List.mem_cons.mpr (.inl eq)
        · apply List.mem_cons_of_mem
          rcases List.mem_cons.mp hx with rfl | ht
          · exact tail.seeds y (List.mem_append_left _ hy) (keep hyw eq)
          · exact tail.closed x ht y hy (keep hyw eq)
      · intro P seeds closed x hx
        have pa := seeds a hp hw
        rcases List.mem_cons.mp hx with rfl | ht
        · exact pa
        · apply tail.least P _ _ x ht
          · intro y hy hyw
            have mem := (List.mem_filter.mp hyw).1
            rcases List.mem_append.mp hy with hn | before
            · exact closed a pa y hn mem
            · exact seeds y before mem
          · intro y py z hz hzw
            exact closed y py z hz (List.mem_filter.mp hzw).1

inductive Reaches (next : Actor → List Actor) (seeds : List Actor) : Actor → Prop
  | seed {a} : a ∈ seeds → Reaches next seeds a
  | step {a b} : Reaches next seeds a → b ∈ next a → Reaches next seeds b

private def search [DecidableEq Actor] (vertices : List Actor) (next : Actor → List Actor)
    (seeds : List Actor) : List Actor := visit next vertices.length vertices seeds

private theorem search_exact [DecidableEq Actor] (vertices : List Actor) (next : Actor → List Actor)
    (seeds : List Actor) (inside : ∀ a ∈ seeds, a ∈ vertices)
    (neighbors : ∀ a ∈ vertices, ∀ b ∈ next a, b ∈ vertices) (b : Actor) :
    b ∈ search vertices next seeds ↔ Reaches next seeds b := by
  have spec := visit_spec next vertices.length vertices seeds (Nat.le_refl _)
  constructor
  · exact spec.least (Reaches next seeds) (fun _ h _ => .seed h) (fun _ h _ e _ => .step h e) b
  · intro reached
    induction reached with
    | seed h => exact spec.seeds _ h (inside _ h)
    | step _ edge ih => exact spec.closed _ ih _ edge (neighbors _ (spec.within _ ih) _ edge)

private theorem positive_path (next : Actor → List Actor) (a b : Actor) :
    Reaches next (next a) b ↔ Chain (fun x y => y ∈ next x) a b := by
  constructor
  · intro h
    induction h with
    | seed e => exact .single e
    | step _ e ih => exact .tail ih e
  · intro h
    induction h with
    | single e => exact .seed e
    | tail _ e ih => exact .step ih e

/-- Sibling edges after remapping extension targets and requirements. Children
are indexed by position, including children with identical descriptors.
Descriptor validation has already checked provision-name uniqueness. -/
def childProviders [DecidableEq Key] (p : PluginSpec Key) (pl : Placement Key)
    (i : Fin p.children.length) : List (Fin p.children.length) :=
  (List.finRange p.children.length).filter fun j =>
    (effectiveChildRequires p p.children[i] pl).any (fun k => decide (k ∈ p.children[j].provides))

def ChildEdge [DecidableEq Key] (p : PluginSpec Key) (pl : Placement Key)
    (i j : Fin p.children.length) : Prop :=
  ∃ k ∈ effectiveChildRequires p p.children[i] pl, k ∈ p.children[j].provides

private theorem mem_vertices {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  simp [List.finRange, List.mem_ofFn]

private theorem childProviders_iff [DecidableEq Key] {p : PluginSpec Key} {pl : Placement Key}
    {i j : Fin p.children.length} : j ∈ childProviders p pl i ↔ ChildEdge p pl i j := by
  simp [childProviders, ChildEdge, mem_vertices]

/-- Search from each child's direct providers for a nonempty path back to the
child. A self-edge is rejected even in a one-child descriptor. -/
def checkChildCycles [DecidableEq Key] (p : PluginSpec Key) (pl : Placement Key) : Bool :=
  let vertices := List.finRange p.children.length
  let next := childProviders p pl
  vertices.all fun i => decide (i ∉ search vertices next (next i))

theorem checkChildCycles_iff [DecidableEq Key] (p : PluginSpec Key) (pl : Placement Key) :
    checkChildCycles p pl = true ↔ Acyclic (ChildEdge p pl) := by
  have edge : (fun i j => j ∈ childProviders p pl i) = ChildEdge p pl := by
    funext i j; exact propext childProviders_iff
  have cycle (i : Fin p.children.length) :
      i ∈ search (List.finRange _) (childProviders p pl) (childProviders p pl i) ↔
        Chain (ChildEdge p pl) i i := by
    rw [search_exact _ _ _ (fun x _ => mem_vertices x) (fun _ _ x _ => mem_vertices x),
      positive_path, edge]
  simp [checkChildCycles, Acyclic, cycle, mem_vertices]

theorem child_self_dependency_rejected [DecidableEq Key] {p : PluginSpec Key} {pl : Placement Key}
    {i : Fin p.children.length} (self : ChildEdge p pl i i) : checkChildCycles p pl = false := by
  cases h : checkChildCycles p pl with
  | false => rfl
  | true => exact False.elim ((checkChildCycles_iff p pl).mp h i (.single self))

/-- The handle map includes dormant handles. Requirements affect activation,
while extension targets determine detach edges. -/
structure HandleInfo (Handle Key : Type) where
  id : Handle
  owned : List Key
  installed : List Key
  targets : List Key
  requires : List Key := []
  active : Bool := true
  legacy : Bool := false
  deriving DecidableEq, Repr

def handlesTargeting [DecidableEq Key] (hs : List (HandleInfo Handle Key)) (key : Key) : List Handle :=
  (hs.filter fun h => decide (key ∈ h.targets)).map (·.id)

def dependents [DecidableEq Key] [DecidableEq Handle] (hs : List (HandleInfo Handle Key)) (owner : Handle) :
    List Handle :=
  ((hs.filter fun h => h.id == owner).flatMap (·.owned)).flatMap (handlesTargeting hs)

theorem mem_dependents [DecidableEq Key] [DecidableEq Handle] {hs : List (HandleInfo Handle Key)} {a b} :
    b ∈ dependents hs a ↔ ∃ owner ∈ hs, owner.id = a ∧ ∃ key ∈ owner.owned,
      ∃ child ∈ hs, child.id = b ∧ key ∈ child.targets := by
  simp only [dependents, handlesTargeting, List.mem_flatMap, List.mem_map, List.mem_filter,
    beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨o, ⟨ho, eq⟩, hk⟩, c, ⟨hc, target⟩, id⟩
    exact ⟨o, ho, eq, k, hk, c, hc, id, target⟩
  · rintro ⟨o, ho, eq, k, hk, c, hc, id, target⟩
    exact ⟨k, ⟨o, ⟨ho, eq⟩, hk⟩, c, ⟨hc, target⟩, id⟩

def BlocksDetach (owner child : HandleInfo Handle Key) : Prop :=
  child.id ≠ owner.id ∧ (∃ k ∈ owner.owned, k ∈ child.targets) ∧
    (child.legacy = true ∨ ∃ k ∈ owner.installed, k ∈ child.targets)

def blocking [DecidableEq Key] [DecidableEq Handle] (owner child : HandleInfo Handle Key) : Bool :=
  child.id != owner.id && owner.owned.any (fun k => decide (k ∈ child.targets)) &&
    (child.legacy || owner.installed.any (fun k => decide (k ∈ child.targets)))

@[simp] theorem blocking_iff [DecidableEq Key] [DecidableEq Handle] (owner child : HandleInfo Handle Key) :
    blocking owner child = true ↔ BlocksDetach owner child := by simp [blocking, BlocksDetach, and_assoc]

/-- As in detach, an unknown root fails. Successful cascade results represent
the handles to retire, independent of iteration order of Clojure key sets. -/
def cascadeHandles [DecidableEq Key] [DecidableEq Handle] (hs : List (HandleInfo Handle Key))
    (root : Handle) (cascade : Bool) : Option (List Handle) := do
  let owner ← hs.find? (fun h => h.id == root)
  if cascade then return search (hs.map (·.id)) (dependents hs) [root]
  else if hs.any (blocking owner) then none else some [root]

theorem cascade_exact [DecidableEq Key] [DecidableEq Handle] {hs : List (HandleInfo Handle Key)} {root owner}
    (found : hs.find? (fun h => h.id == root) = some owner) :
    ∃ result, cascadeHandles hs root true = some result ∧ result.Nodup ∧
      ∀ h, h ∈ result ↔ Reaches (dependents hs) [root] h := by
  have rootEq : owner.id = root := beq_iff_eq.mp (List.find?_some (p := fun h : HandleInfo Handle Key => h.id == root) found)
  have present : root ∈ hs.map (·.id) := List.mem_map.mpr ⟨owner, List.mem_of_find?_eq_some found, rootEq⟩
  let vertices := hs.map HandleInfo.id
  refine ⟨search vertices (dependents hs) [root], by simp [cascadeHandles, found, vertices],
    (visit_spec (dependents hs) vertices.length vertices [root] (Nat.le_refl _)).once, ?_⟩
  intro b
  apply search_exact
  · intro a ha; obtain rfl : a = root := by simpa using ha
    exact present
  · intro _ _ b hb
    obtain ⟨_, _, _, _, _, child, hc, id, _⟩ := mem_dependents.mp hb
    exact List.mem_map.mpr ⟨child, hc, id⟩

theorem cascade_downward_closed [DecidableEq Key] [DecidableEq Handle] {hs : List (HandleInfo Handle Key)}
    {root owner result} (found : hs.find? (fun h => h.id == root) = some owner)
    (ok : cascadeHandles hs root true = some result) {a b} (included : a ∈ result) (edge : b ∈ dependents hs a) :
    b ∈ result := by
  obtain ⟨_, eq, _, exactSet⟩ := cascade_exact found
  cases eq.symm.trans ok
  exact (exactSet b).mpr (.step ((exactSet a).mp included) edge)

/-- A consumer may target unrelated entrypoints. It survives as long as no
reachable owner's target edge leads to it, regardless of its requirements. -/
theorem survives_without_reachable_target [DecidableEq Key] [DecidableEq Handle]
    {hs : List (HandleInfo Handle Key)} {root owner result}
    (found : hs.find? (fun h => h.id == root) = some owner) (ok : cascadeHandles hs root true = some result)
    {h} (other : h ≠ root)
    (noTarget : ∀ o ∈ hs, Reaches (dependents hs) [root] o.id → ∀ k ∈ o.owned,
      ∀ c ∈ hs, c.id = h → k ∉ c.targets) : h ∉ result := by
  obtain ⟨_, eq, _, exactSet⟩ := cascade_exact found
  cases eq.symm.trans ok
  intro mem
  cases (exactSet h).mp mem with
  | seed hroot => exact other (by simpa using hroot)
  | step reached edge =>
    obtain ⟨o, ho, oid, k, hk, c, hc, id, target⟩ := mem_dependents.mp edge
    exact noTarget o ho (oid.symm ▸ reached) k hk c hc id target

theorem requirement_only_survives [DecidableEq Key] [DecidableEq Handle] {hs : List (HandleInfo Handle Key)}
    {root owner result} (found : hs.find? (fun h => h.id == root) = some owner)
    (ok : cascadeHandles hs root true = some result) {h} (other : h ≠ root)
    (onlyRequires : ∀ c ∈ hs, c.id = h → c.targets = []) : h ∉ result := by
  apply survives_without_reachable_target found ok other
  intro _ _ _ k _ c hc id
  simp [onlyRequires c hc id]

theorem noncascade_blocking_iff [DecidableEq Key] [DecidableEq Handle] {hs : List (HandleInfo Handle Key)}
    {root owner} (found : hs.find? (fun h => h.id == root) = some owner) :
    cascadeHandles hs root false = some [root] ↔ ∀ child ∈ hs, ¬ BlocksDetach owner child := by
  simp [cascadeHandles, found, blocking_iff]

theorem noncascade_rejected_iff [DecidableEq Key] [DecidableEq Handle] {hs : List (HandleInfo Handle Key)}
    {root owner} (found : hs.find? (fun h => h.id == root) = some owner) :
    cascadeHandles hs root false = none ↔ ∃ child ∈ hs, BlocksDetach owner child := by
  simp [cascadeHandles, found, blocking_iff]

/-! Ownership is checked on two sources of information. A realized child and
its live handle's declaration are different claims on the same logical owner.
A dormant declaration alone still reserves its name. -/

inductive Owner (Actor Handle : Type) where
  | root (actor : Actor)
  | handle (id : Handle)
  deriving DecidableEq, Repr

inductive Origin (Actor Handle D : Type) where
  | root (actor : Actor)
  | resident (handle : Handle)
  | declared (handle : Handle) (spec : D)
  deriving DecidableEq, Repr

structure Claim (Actor Handle Key D : Type) where
  key : Key
  origin : Origin Actor Handle D
  deriving DecidableEq, Repr

variable {D : Type}

def Claim.owner (c : Claim Actor Handle Key D) : Owner Actor Handle :=
  match c.origin with
  | .root actor => .root actor
  | .resident h | .declared h _ => .handle h

def Compatible (left right : List (Claim Actor Handle Key D)) : Prop :=
  ∀ a ∈ left, ∀ b ∈ right, a.key = b.key → a.owner = b.owner

def UniqueOwnership (state : List (Claim Actor Handle Key D)) : Prop := Compatible state state

theorem empty_unique : UniqueOwnership ([] : List (Claim Actor Handle Key D)) := by
  intro a ha; cases ha

theorem resident_declaration_same_owner {s : List (Claim Actor Handle Key D)} (unique : UniqueOwnership s)
    {k a h d} (resident : ⟨k, .resident a⟩ ∈ s) (declared : ⟨k, .declared h d⟩ ∈ s) : a = h :=
  Owner.handle.inj (unique _ resident _ declared rfl)

theorem root_disjoint_owned {s : List (Claim Actor Handle Key D)} (unique : UniqueOwnership s)
    {k actor} (root : ⟨k, .root actor⟩ ∈ s) (h : Handle) (d : D) : ⟨k, .declared h d⟩ ∉ s := by
  intro resident
  cases unique _ root _ resident rfl

private def residentClaims (present : Handle → Key → Bool) (c : Claim Actor Handle Key D) :
    List (Claim Actor Handle Key D) :=
  match c.origin with
  | .root _ => [c]
  | .resident _ => []
  | .declared h _ => if present h c.key then [c, ⟨c.key, .resident h⟩] else [c]

/-- Quiescence may realize children of an unrelated live handle or retire its
resident children. The persistent declaration supplies their logical owner. -/
def refreshResidents (s : List (Claim Actor Handle Key D)) (present : Handle → Key → Bool) :=
  s.flatMap (residentClaims present)

private theorem residentClaim_source (present : Handle → Key → Bool) {a c : Claim Actor Handle Key D}
    (mem : c ∈ residentClaims present a) : c.key = a.key ∧ c.owner = a.owner := by
  obtain ⟨k, origin⟩ := a
  cases origin with
  | root =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl, rfl⟩
  | resident => cases mem
  | declared h d =>
    by_cases isPresent : present h k = true
    · simp [residentClaims, isPresent] at mem
      rcases mem with rfl | rfl <;> exact ⟨rfl, rfl⟩
    · obtain rfl : c = ⟨k, .declared h d⟩ := by simpa [residentClaims, isPresent] using mem
      exact ⟨rfl, rfl⟩

theorem refreshResidents_preserves_ownership {s : List (Claim Actor Handle Key D)} (old : UniqueOwnership s)
    (present : Handle → Key → Bool) : UniqueOwnership (refreshResidents s present) := by
  intro a ha b hb same
  obtain ⟨a₀, ha₀, fromA⟩ := List.mem_flatMap.mp ha
  obtain ⟨b₀, hb₀, fromB⟩ := List.mem_flatMap.mp hb
  obtain ⟨ak, ao⟩ := residentClaim_source present fromA
  obtain ⟨bk, bo⟩ := residentClaim_source present fromB
  exact ao.trans ((old a₀ ha₀ b₀ hb₀ (ak.symm.trans (same.trans bk))).trans bo.symm)

private theorem unique_append {s t : List (Claim Actor Handle Key D)} (left : UniqueOwnership s)
    (right : UniqueOwnership t) (cross : Compatible s t) : UniqueOwnership (s ++ t) := by
  intro a ha b hb same
  rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
  · exact left a ha b hb same
  · exact cross a ha b hb same
  · exact (cross b hb a ha same.symm).symm
  · exact right a ha b hb same

private def fresh [DecidableEq Key] (s batch : List (Claim Actor Handle Key D)) : Bool :=
  s.all fun a => batch.all fun b => decide (a.key ≠ b.key)

private def insertFresh [DecidableEq Key] (s batch : List (Claim Actor Handle Key D)) :
    Option (List (Claim Actor Handle Key D)) :=
  if fresh s batch then some (s ++ batch) else none

private theorem insertFresh_preserves [DecidableEq Key] {s batch out : List (Claim Actor Handle Key D)}
    (old : UniqueOwnership s) (new : UniqueOwnership batch) (ok : insertFresh s batch = some out) :
    UniqueOwnership out := by
  unfold insertFresh at ok
  split at ok
  · rename_i guard
    cases ok
    apply unique_append old new
    intro a ha b hb eq
    have ne := List.all_eq_true.mp (List.all_eq_true.mp guard a ha) b hb
    exact False.elim ((of_decide_eq_true ne) eq)
  · cases ok

def register [DecidableEq Key] (s : List (Claim Actor Handle Key D)) (actor : Actor) (k : Key) :=
  insertFresh s [⟨k, .root actor⟩]

theorem register_preserves_ownership [DecidableEq Key] {s out : List (Claim Actor Handle Key D)}
    (old : UniqueOwnership s) {actor k} (ok : register s actor k = some out) : UniqueOwnership out := by
  apply insertFresh_preserves old _ ok
  intro a ha b hb _
  simp only [List.mem_singleton] at ha hb
  rw [ha, hb]

structure Plan (Handle Key D : Type) where
  handle : Handle
  declarations : List (Key × D)
  realized : List Key
  targets : List Key := []
  deriving DecidableEq, Repr

def Plan.empty (h : Handle) : Plan Handle Key D := ⟨h, [], [], []⟩

def Plan.names (p : Plan Handle Key D) := p.declarations.map Prod.fst

def Plan.valid [DecidableEq Key] (p : Plan Handle Key D) : Bool :=
  decide p.names.Nodup && p.realized.all fun k => decide (k ∈ p.names)

def Plan.claims (p : Plan Handle Key D) : List (Claim Actor Handle Key D) :=
  p.realized.map (fun k => ⟨k, .resident p.handle⟩) ++
    p.declarations.map (fun (k, d) => ⟨k, .declared p.handle d⟩)

private theorem plan_owner {p : Plan Handle Key D} {c : Claim Actor Handle Key D}
    (hc : c ∈ p.claims) : c.owner = .handle p.handle := by
  rcases List.mem_append.mp hc with hr | hd
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; rfl
  · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hd; rfl

/-- The public host has allocated the handle. This projection checks its names
against both resident provisions and dormant reservations. -/
def attach [DecidableEq Key] (s : List (Claim Actor Handle Key D)) (p : Plan Handle Key D) :=
  if p.valid then insertFresh s p.claims else none

theorem attach_preserves_ownership [DecidableEq Key] {s out : List (Claim Actor Handle Key D)}
    (old : UniqueOwnership s) {p} (ok : attach s p = some out) : UniqueOwnership out := by
  unfold attach at ok
  split at ok
  · apply insertFresh_preserves old _ ok
    exact fun _ ha _ hb _ => (plan_owner ha).trans (plan_owner hb).symm
  · cases ok

def detach [DecidableEq Handle] (s : List (Claim Actor Handle Key D)) (retired : List Handle) :=
  s.filter fun c => match c.owner with
    | .root _ => true
    | .handle h => decide (h ∉ retired)

theorem detach_preserves_ownership [DecidableEq Handle] {s : List (Claim Actor Handle Key D)}
    (old : UniqueOwnership s) (retired : List Handle) : UniqueOwnership (detach s retired) :=
  fun a ha b hb => old a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1

/-- Base and callback tokens use the equality of the host's declaration values.
In particular two different function objects may carry distinct predicate IDs. -/
structure Declaration (Base PredicateId : Type) where
  base : Base
  accepts : PredicateId
  unmodifiable : Bool := false
  allowConstraintRewrite : Bool := false
  deriving DecidableEq, Repr

variable {Base PredicateId : Type}

def Declaration.options (d : Declaration Base PredicateId) (interpret : PredicateId → Base → Bool) :
    CordisHost.Slot.Options Base :=
  ⟨interpret d.accepts, d.unmodifiable, d.allowConstraintRewrite⟩

def renewalAllowed [DecidableEq Base] [DecidableEq PredicateId] (old : Declaration Base PredicateId)
    (replacement : Option (Declaration Base PredicateId)) (targeted : Bool) : Bool :=
  match replacement with
  | none => !targeted
  | some new =>
    if old.unmodifiable then decide (new = old)
    else !(new.unmodifiable && targeted)

theorem protected_renewal_iff [DecidableEq Base] [DecidableEq PredicateId]
    {old new : Declaration Base PredicateId} (locked : old.unmodifiable = true) (targeted : Bool) :
    renewalAllowed old (some new) targeted = true ↔ new = old := by simp [renewalAllowed, locked]

theorem locking_targeted_rejected [DecidableEq Base] [DecidableEq PredicateId]
    {old new : Declaration Base PredicateId} (openSlot : old.unmodifiable = false)
    (locks : new.unmodifiable = true) : renewalAllowed old (some new) true = false := by
  simp [renewalAllowed, openSlot, locks]

theorem omission_iff_untargeted [DecidableEq Base] [DecidableEq PredicateId]
    (old : Declaration Base PredicateId) (targeted : Bool) :
    renewalAllowed old none targeted = true ↔ targeted = false := by simp [renewalAllowed]

private def compatible [DecidableEq Actor] [DecidableEq Handle] [DecidableEq Key]
    (s t : List (Claim Actor Handle Key D)) : Bool :=
  s.all fun a => t.all fun b => decide (a.key = b.key → a.owner = b.owner)

private theorem compatible_iff [DecidableEq Actor] [DecidableEq Handle] [DecidableEq Key]
    (s t : List (Claim Actor Handle Key D)) : compatible s t = true ↔ Compatible s t := by
  simp only [compatible, Compatible, List.all_eq_true, decide_eq_true_eq]

def Plan.declarationAt [DecidableEq Key] (p : Plan Handle Key D) (k : Key) : Option D :=
  (p.declarations.find? (fun entry => entry.1 == k)).map Prod.snd

/-- Only surviving external handles and the replacement targets participate.
Both active and dormant live attachments are counted. -/
def targetedAfter [DecidableEq Key] [DecidableEq Handle] (hs : List (HandleInfo Handle Key))
    (plans : List (Plan Handle Key D)) (k : Key) : Bool :=
  hs.any (fun h => decide (h.id ∉ plans.map (·.handle) ∧ k ∈ h.targets)) ||
    plans.any (fun p => decide (k ∈ p.targets))

theorem targetedAfter_iff [DecidableEq Key] [DecidableEq Handle] (hs : List (HandleInfo Handle Key))
    (plans : List (Plan Handle Key D)) (k : Key) :
    targetedAfter hs plans k = true ↔
      (∃ h ∈ hs, h.id ∉ plans.map (·.handle) ∧ k ∈ h.targets) ∨ (∃ p ∈ plans, k ∈ p.targets) := by
  simp [targetedAfter]

abbrev DeclClaim (Actor Handle Key Base PredicateId : Type) :=
  Claim Actor Handle Key (Declaration Base PredicateId)

def retainsClaim [DecidableEq Key] [DecidableEq Handle] [DecidableEq Base] [DecidableEq PredicateId]
    (hs : List (HandleInfo Handle Key)) (plans : List (Plan Handle Key (Declaration Base PredicateId)))
    (c : DeclClaim Actor Handle Key Base PredicateId) : Bool :=
  match c.origin with
  | .declared h old =>
    match plans.find? (fun p => p.handle == h) with
    | none => true
    | some p => renewalAllowed old (p.declarationAt c.key) (targetedAfter hs plans c.key)
  | _ => true

section Reload
variable [DecidableEq Key] [DecidableEq Handle] [DecidableEq Actor]
variable [DecidableEq Base] [DecidableEq PredicateId]
local notation "State" => List (DeclClaim Actor Handle Key Base PredicateId)
local notation "Plans" => List (Plan Handle Key (Declaration Base PredicateId))

/-- Atomic multi-handle replacement in the reservation projection. Check against
the original reservations before removing old claims, so another handle cannot
acquire an omitted old name in the same reload. -/
def reload (s : State) (hs : List (HandleInfo Handle Key)) (plans : Plans) : Option State :=
  let batch := plans.flatMap Plan.claims
  if plans.all (fun p => p.valid && hs.any (fun h => h.id == p.handle)) &&
      decide (plans.map (·.handle)).Nodup &&
      compatible s batch && compatible batch batch && s.all (retainsClaim hs plans) then
    some (detach s (plans.map (·.handle)) ++ batch)
  else none

private theorem reload_checks {s out : State} {hs} {plans : Plans} (ok : reload s hs plans = some out) :
    let batch := plans.flatMap Plan.claims
    out = detach s (plans.map (·.handle)) ++ batch ∧ Compatible s batch ∧
      UniqueOwnership batch ∧ ∀ c ∈ s, retainsClaim hs plans c = true := by
  unfold reload at ok
  dsimp only at ok ⊢
  split at ok
  · rename_i guard
    simp only [Bool.and_eq_true, compatible_iff, List.all_eq_true] at guard
    exact ⟨(Option.some.inj ok).symm, guard.1.1.2, guard.1.2, guard.2⟩
  · cases ok

theorem reload_preserves_ownership {s out : State} (old : UniqueOwnership s) {hs} {plans : Plans}
    (ok : reload s hs plans = some out) : UniqueOwnership out := by
  obtain ⟨rfl, cross, batch, _⟩ := reload_checks ok
  apply unique_append (detach_preserves_ownership old _) batch
  exact fun a ha => cross a (List.mem_filter.mp ha).1

/-- Even a name omitted by its old owner cannot be transferred to another
replacement in the same batch. Old root and dormant claims participate. -/
theorem reload_preserves_reserved_owner {s out : State} {hs} {plans : Plans} (ok : reload s hs plans = some out)
    {old} (reserved : old ∈ s) {p} (selected : p ∈ plans) {d} (claimed : (old.key, d) ∈ p.declarations) :
    old.owner = .handle p.handle := by
  have newClaim : (⟨old.key, .declared p.handle d⟩ : DeclClaim Actor Handle Key Base PredicateId) ∈
      plans.flatMap Plan.claims :=
    List.mem_flatMap.mpr ⟨p, selected, List.mem_append_right _ (List.mem_map.mpr ⟨_, claimed, rfl⟩)⟩
  exact (reload_checks ok).2.1 old reserved _ newClaim rfl

theorem reload_checks_owned_declaration {s out : State} {hs} {plans : Plans} (ok : reload s hs plans = some out)
    {h k old} (owned : ⟨k, .declared h old⟩ ∈ s) {plan}
    (selected : plans.find? (fun p => p.handle == h) = some plan) :
    renewalAllowed old (plan.declarationAt k) (targetedAfter hs plans k) = true := by
  have checked := (reload_checks ok).2.2.2 _ owned
  simpa [retainsClaim, selected] using checked

/-- The premise uses the handle declaration, so the theorem also applies when
the owning fiber or its install child is inactive or has not been instantiated. -/
theorem reload_retains_unmodifiable {s out : State} {hs} {plans : Plans} (ok : reload s hs plans = some out)
    {h k old} (owned : ⟨k, .declared h old⟩ ∈ s) (locked : old.unmodifiable = true) {plan new}
    (selected : plans.find? (fun p => p.handle == h) = some plan) (kept : plan.declarationAt k = some new) :
    new = old := by
  have check := reload_checks_owned_declaration ok owned selected
  rw [kept] at check
  exact (protected_renewal_iff locked _).mp check

theorem reload_retains_base_options {s out : State} {hs} {plans : Plans} (ok : reload s hs plans = some out)
    {h k old} (owned : ⟨k, .declared h old⟩ ∈ s) (locked : old.unmodifiable = true) {plan new}
    (selected : plans.find? (fun p => p.handle == h) = some plan) (kept : plan.declarationAt k = some new)
    (interpret : PredicateId → Base → Bool) : new.base = old.base ∧ new.options interpret = old.options interpret := by
  cases reload_retains_unmodifiable ok owned locked selected kept
  exact ⟨rfl, rfl⟩

theorem reload_rejects_locking_targeted {s : State} {hs} {plans : Plans}
    {h k old} (owned : ⟨k, .declared h old⟩ ∈ s) (openSlot : old.unmodifiable = false) {plan new}
    (selected : plans.find? (fun p => p.handle == h) = some plan) (kept : plan.declarationAt k = some new)
    (locks : new.unmodifiable = true) (targeted : targetedAfter hs plans k = true) : reload s hs plans = none := by
  cases outcome : reload s hs plans with
  | none => rfl
  | some out =>
    have check := reload_checks_owned_declaration outcome owned selected
    simp [kept, targeted, locking_targeted_rejected openSlot locks] at check

theorem reload_omits_only_untargeted {s out : State} {hs} {plans : Plans} (ok : reload s hs plans = some out)
    {h k old} (owned : ⟨k, .declared h old⟩ ∈ s) {plan}
    (selected : plans.find? (fun p => p.handle == h) = some plan) (omitted : plan.declarationAt k = none) :
    targetedAfter hs plans k = false := by
  have check := reload_checks_owned_declaration ok owned selected
  rw [omitted] at check
  exact (omission_iff_untargeted _ _).mp check

/-- A replacement may legitimately drop all declarations, protected ones
included, when every omitted name has no surviving attachment. -/
theorem reload_allows_untargeted_omission {s : State} {hs : List (HandleInfo Handle Key)} {h : Handle}
    (live : ∃ info ∈ hs, info.id = h)
    (untargeted : ∀ k old, (⟨k, .declared h old⟩ : DeclClaim Actor Handle Key Base PredicateId) ∈ s →
      targetedAfter hs [Plan.empty (Key := Key) (D := Declaration Base PredicateId) h] k = false) :
    reload s hs [Plan.empty h] = some (detach s [h]) := by
  have checked : s.all (retainsClaim hs [Plan.empty h]) = true := by
    apply List.all_eq_true.mpr
    rintro ⟨k, origin⟩ hc
    cases origin with
    | root | resident => rfl
    | declared owner old =>
      by_cases same : h = owner
      · subst owner
        have free := untargeted k old hc
        simpa [retainsClaim, Plan.empty, Plan.declarationAt, renewalAllowed] using free
      · simp [retainsClaim, Plan.empty, same]
  have present : (hs.any (fun info => info.id == h)) = true := by simpa using live
  simpa [reload, Plan.empty, Plan.valid, Plan.names, Plan.claims, compatible, present] using checked

end Reload

/-- Contents published by a single writer after computing an immutable registry edit. -/
structure Snapshot (Bindings Handles Definitions : Type) where
  bindings : Bindings
  handles : Handles
  definitions : Definitions
  deriving DecidableEq, Repr

def commitEdit {State Error Reply : Type} (prior : State) (edit : State → Except Error (State × Reply)) :
    State × Except Error Reply :=
  match edit prior with
  | .error e => (prior, .error e)
  | .ok (after, answer) => (after, .ok answer)

theorem failed_edit_rollback {State Error Reply : Type} {prior : State} {edit : State → Except Error (State × Reply)}
    {error} (failed : edit prior = .error error) : commitEdit prior edit = (prior, .error error) := by
  simp [commitEdit, failed]

theorem failed_after_staging_rollback {State Error Reply : Type} {prior staged : State}
    (prepare : State → Except Error State) (finish : State → Except Error (State × Reply))
    (prepared : prepare prior = .ok staged) {e} (failed : finish staged = .error e) :
    commitEdit prior (fun s => (prepare s).bind finish) = (prior, .error e) :=
  failed_edit_rollback (by simp [prepared, Except.bind, failed])

theorem failed_publication_preserves_fields {Bindings Handles Definitions Error Reply : Type}
    {prior : Snapshot Bindings Handles Definitions}
    {edit : Snapshot Bindings Handles Definitions → Except Error (Snapshot Bindings Handles Definitions × Reply)} {error}
    (failed : edit prior = .error error) :
    let published := (commitEdit prior edit).1
    published.bindings = prior.bindings ∧ published.handles = prior.handles ∧
      published.definitions = prior.definitions := by simp [failed_edit_rollback failed]

end CordisHost.Lifecycle

run_cmd Cordis.AxiomAudit.check `CordisHost.Lifecycle
