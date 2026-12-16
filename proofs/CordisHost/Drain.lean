import Cordis.AxiomAudit

/-!
Algebra 2: Epoch-Pinned Lease & Drain Algebra (`CordisHost.Drain`).

Formalizes the 9-phase `LeaseGate` state machine with separate external leases (`extLeases`) and
dependency-lifetime leases (`depLeases`), atomic single-winner `stopping` claim, explicit
`quarantine` vs `forceDestroy` timeout policies, and proves:
- Inductive well-formedness (`GateWF`) across all 11 transitions
- Admission closure (`acquireExt` / `acquireDep` disabled whenever `phase ≠ .open`)
- Dependency-barrier safety (neither normal nor forced stop can be claimed while `depLeases ≠ []`)
- Strict no-use-after-close under `quarantine`
- At-most-once stop claim (`stopClaims ≤ 1`, including after forced timeout + late releases)
- Commutativity of concurrent releases & stale/duplicate release safety
- Strict decrease of `drainSteps` on EVERY draining/quarantined/stopping progress step, including
  late `releaseExt` inside `.stopping true`!
-/
namespace CordisHost.Drain

/-- Per-adapter timeout policy on drain expiry. -/
inductive TimeoutPolicy where
  | quarantine
  | forceDestroy
  deriving DecidableEq, Repr

/-- Explicit outcome reported by a host adapter's `stop!` invocation. -/
inductive StopOutcome (StopErr : Type) where
  | confirmed
  | failed (err : StopErr)
  | unknown
  deriving DecidableEq, Repr

/-- Stop-release evidence for discharging outgoing dependency leases. -/
inductive StopEvidence where
  | adapterConfirmed
  | operatorForceAck
  deriving DecidableEq, Repr

/-- Nine explicit lifecycle phases of a single resource incarnation's `LeaseGate`. -/
inductive DrainPhase (StopErr : Type) where
  | reserved
  | abortedNoAlloc
  | open
  | draining (deadline : Nat)
  | quarantined
  | stopping (forced : Bool)
  | closed
  | stopFailed (err : StopErr)
  | stopUnknown
  deriving DecidableEq, Repr

/-- Epoch-pinned lease gate owned by one realized resource incarnation. -/
structure LeaseGate (InstId StopErr : Type) where
  incarnation   : InstId
  timeoutPolicy : TimeoutPolicy
  phase         : DrainPhase StopErr
  nextSeq       : Nat
  extLeases     : List Nat
  depLeases     : List InstId
  stopClaims    : Nat
  deriving DecidableEq, Repr

section Transitions

variable {InstId StopErr : Type} [DecidableEq InstId]

/-- Initial reserved gate when an incarnation ID is allocated. -/
def Gate.reserve (inc : InstId) (pol : TimeoutPolicy) : LeaseGate InstId StopErr :=
  { incarnation := inc
    timeoutPolicy := pol
    phase := .reserved
    nextSeq := 0
    extLeases := []
    depLeases := []
    stopClaims := 0 }

/-- Transition 1: `reserved → open`. -/
def activate (g : LeaseGate InstId StopErr) : Option (LeaseGate InstId StopErr) :=
  match g.phase with
  | .reserved => some { g with phase := .open }
  | _ => none

/-- Transition 2: `reserved → abortedNoAlloc` (zero-ticket start failure). -/
def abortUnused (g : LeaseGate InstId StopErr) : Option (LeaseGate InstId StopErr) :=
  match g.phase with
  | .reserved =>
    if g.extLeases.isEmpty && g.depLeases.isEmpty && g.stopClaims == 0 then
      some { g with phase := .abortedNoAlloc }
    else none
  | _ => none

/-- Transition 3: `reserved → stopping false` (partial-ticket start failure). -/
def abortWithPartial (g : LeaseGate InstId StopErr) : Option (LeaseGate InstId StopErr) :=
  match g.phase with
  | .reserved =>
    if g.extLeases.isEmpty && g.depLeases.isEmpty && g.stopClaims == 0 then
      some { g with phase := .stopping false, stopClaims := g.stopClaims + 1 }
    else none
  | _ => none

/-- Transition 4: acquire a fresh external lease token (only when `.open`). -/
def acquireExt (g : LeaseGate InstId StopErr) : Option (LeaseGate InstId StopErr × Nat) :=
  match g.phase with
  | .open =>
    let s := g.nextSeq
    some ({ g with nextSeq := s + 1, extLeases := s :: g.extLeases }, s)
  | _ => none

/-- Transition 5: release an external lease (wrong incarnation or absent token is a no-op). -/
def releaseExt (g : LeaseGate InstId StopErr) (inc : InstId) (s : Nat) : LeaseGate InstId StopErr :=
  if inc == g.incarnation && s ∈ g.extLeases then
    { g with extLeases := g.extLeases.filter (· != s) }
  else g

/-- Transition 6: acquire a dependency-lifetime lease (only when `.open` and not duplicate). -/
def acquireDep (g : LeaseGate InstId StopErr) (depInst : InstId) : Option (LeaseGate InstId StopErr) :=
  match g.phase with
  | .open =>
    if depInst ∈ g.depLeases then none
    else some { g with depLeases := depInst :: g.depLeases }
  | _ => none

/-- Transition 7: release a dependency-lifetime lease (invoked atomically by host discharge). -/
def releaseDep (g : LeaseGate InstId StopErr) (inc : InstId) (depInst : InstId) :
    LeaseGate InstId StopErr :=
  if inc == g.incarnation && depInst ∈ g.depLeases then
    { g with depLeases := g.depLeases.filter (· != depInst) }
  else g

/-- Transition 8: begin draining an `.open` gate with a monotonic deadline. -/
def beginDrain (g : LeaseGate InstId StopErr) (deadline : Nat) : Option (LeaseGate InstId StopErr) :=
  match g.phase with
  | .open => some { g with phase := .draining deadline }
  | _ => none

/-- Transition 9: atomic single-winner normal stop claim (`extLeases = [] ∧ depLeases = []`). -/
def claimNormalStop (g : LeaseGate InstId StopErr) : Option (LeaseGate InstId StopErr) :=
  match g.phase with
  | .draining _ | .quarantined =>
    if g.extLeases.isEmpty && g.depLeases.isEmpty then
      some { g with phase := .stopping false, stopClaims := g.stopClaims + 1 }
    else none
  | _ => none

/-- Transition 10: timeout expiry at monotonic `now ≥ deadline` while leases remain.
Quarantines whenever `timeoutPolicy = .quarantine` OR `depLeases ≠ []`; claims forced stop
only when `timeoutPolicy = .forceDestroy ∧ depLeases = []`. -/
def triggerTimeout (g : LeaseGate InstId StopErr) (now : Nat) : Option (LeaseGate InstId StopErr) :=
  match g.phase with
  | .draining deadline =>
    if now ≥ deadline && (!g.extLeases.isEmpty || !g.depLeases.isEmpty) then
      if g.timeoutPolicy == .forceDestroy && g.depLeases.isEmpty then
        some { g with phase := .stopping true, stopClaims := g.stopClaims + 1 }
      else
        some { g with phase := .quarantined }
    else none
  | _ => none

/-- Transition 11: record adapter stop outcome from `.stopping _`. -/
def completeStop (g : LeaseGate InstId StopErr) (outcome : StopOutcome StopErr) :
    Option (LeaseGate InstId StopErr) :=
  match g.phase with
  | .stopping _ =>
    match outcome with
    | .confirmed => some { g with phase := .closed }
    | .failed err => some { g with phase := .stopFailed err }
    | .unknown => some { g with phase := .stopUnknown }
  | _ => none

/-- Explicit fault recovery (`stopFailed` / `stopUnknown` → `closed`) once tickets are confirmed
and `StopEvidence` is supplied by the host. -/
def resolveFault (g : LeaseGate InstId StopErr) (_ev : StopEvidence) :
    Option (LeaseGate InstId StopErr) :=
  match g.phase with
  | .stopFailed _ | .stopUnknown => some { g with phase := .closed }
  | _ => none

/-- Relational view of one valid `LeaseGate` transition. -/
inductive GateStep : LeaseGate InstId StopErr → LeaseGate InstId StopErr → Prop where
  | activate {g g'} : activate g = some g' → GateStep g g'
  | abortUnused {g g'} : abortUnused g = some g' → GateStep g g'
  | abortWithPartial {g g'} : abortWithPartial g = some g' → GateStep g g'
  | acquireExt {g g' s} : acquireExt g = some (g', s) → GateStep g g'
  | releaseExt {g} (inc : InstId) (s : Nat) : GateStep g (releaseExt g inc s)
  | acquireDep {g g' d} : acquireDep g d = some g' → GateStep g g'
  | releaseDep {g} (inc dep : InstId) : GateStep g (releaseDep g inc dep)
  | beginDrain {g g' dl} : beginDrain g dl = some g' → GateStep g g'
  | claimNormalStop {g g'} : claimNormalStop g = some g' → GateStep g g'
  | triggerTimeout {g g' now} : triggerTimeout g now = some g' → GateStep g g'
  | completeStop {g g' out} : completeStop g out = some g' → GateStep g g'
  | resolveFault {g g' ev} : resolveFault g ev = some g' → GateStep g g'

/-- Inductive well-formedness invariant `GateWF`. -/
structure GateWF (g : LeaseGate InstId StopErr) : Prop where
  extNodup : g.extLeases.Nodup
  extLtNext : ∀ s ∈ g.extLeases, s < g.nextSeq
  depNodup : g.depLeases.Nodup
  preOpenEmpty : (g.phase = .reserved ∨ g.phase = .abortedNoAlloc) →
    g.extLeases = [] ∧ g.depLeases = [] ∧ g.stopClaims = 0
  unclaimedZero :
    (g.phase = .open ∨ (∃ dl, g.phase = .draining dl) ∨ g.phase = .quarantined) →
    g.stopClaims = 0
  claimedOne :
    ((∃ f, g.phase = .stopping f) ∨ g.phase = .closed ∨ (∃ e, g.phase = .stopFailed e) ∨ g.phase = .stopUnknown) →
    g.stopClaims = 1
  normalStopEmpty : g.phase = .stopping false → g.extLeases = [] ∧ g.depLeases = []
  forcedStopGuard : g.phase = .stopping true → g.timeoutPolicy = .forceDestroy ∧ g.depLeases = []
  quarantineNoLeasesAfterClaim :
    g.timeoutPolicy = .quarantine → g.stopClaims = 1 → g.extLeases = [] ∧ g.depLeases = []

/-- Strict transition-count measure for draining/quarantined/stopping progress. -/
def drainSteps (g : LeaseGate InstId StopErr) : Nat :=
  match g.phase with
  | .draining _  => g.extLeases.length + g.depLeases.length + 3
  | .quarantined => g.extLeases.length + g.depLeases.length + 2
  | .stopping _  => g.extLeases.length + 1
  | _            => 0

/-! ### Proofs of All 7 Drain Algebraic Laws -/

omit [DecidableEq InstId] in
/-- Law 1a: `Gate.reserve` satisfies `GateWF`. -/
theorem reserve_wf (inc : InstId) (pol : TimeoutPolicy) :
    GateWF (Gate.reserve inc pol : LeaseGate InstId StopErr) := by
  refine ⟨.nil, ?_, .nil, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro _; exact ⟨rfl, rfl, rfl⟩
  · rintro (h | ⟨_, h⟩ | h) <;> cases h
  · rintro (⟨_, h⟩ | h | ⟨_, h⟩ | h) <;> cases h
  · intro h; cases h
  · intro h; cases h
  · intro _ h; cases h

/-- Law 1b: Every `GateStep` preserves `GateWF`. -/
theorem gateStep_preserves_wf {g g' : LeaseGate InstId StopErr}
    (wf : GateWF g) (step : GateStep g g') : GateWF g' := by
  cases step with
  | activate h =>
    cases hp : g.phase <;> simp [activate, hp] at h
    subst h
    have ⟨he, hd, hs⟩ := wf.preOpenEmpty (.inl hp)
    refine ⟨wf.extNodup, wf.extLtNext, wf.depNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (h | h) <;> cases h
    · intro _; exact hs
    · rintro (⟨_, h⟩ | h | ⟨_, h⟩ | h) <;> cases h
    · intro h; cases h
    · intro h; cases h
    · intro _ h0; rw [hs] at h0; cases h0
  | abortUnused h =>
    cases hp : g.phase <;> simp [abortUnused, hp] at h
    rcases h with ⟨_, rfl⟩
    have ⟨he, hd, hs⟩ := wf.preOpenEmpty (.inl hp)
    refine ⟨wf.extNodup, wf.extLtNext, wf.depNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨he, hd, hs⟩
    · rintro (h | ⟨_, h⟩ | h) <;> cases h
    · rintro (⟨_, h⟩ | h | ⟨_, h⟩ | h) <;> cases h
    · intro h; cases h
    · intro h; cases h
    · intro _ h0; rw [hs] at h0; cases h0
  | abortWithPartial h =>
    cases hp : g.phase <;> simp [abortWithPartial, hp] at h
    rcases h with ⟨_, rfl⟩
    have ⟨he, hd, hs⟩ := wf.preOpenEmpty (.inl hp)
    refine ⟨wf.extNodup, wf.extLtNext, wf.depNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (h | h) <;> cases h
    · rintro (h | ⟨_, h⟩ | h) <;> cases h
    · intro _; simp [hs]
    · intro _; exact ⟨he, hd⟩
    · intro h; cases h
    · intro _ _; exact ⟨he, hd⟩
  | acquireExt h =>
    cases hp : g.phase <;> simp [acquireExt, hp] at h
    rcases h with ⟨rfl, _⟩
    have hs := wf.unclaimedZero (.inl hp)
    refine ⟨?_, ?_, wf.depNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine List.nodup_cons.mpr ⟨fun hmem => Nat.lt_irrefl _ (wf.extLtNext _ hmem), wf.extNodup⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (wf.extLtNext x hx')
    · rintro (h | h) <;> cases h
    · intro _; exact hs
    · rintro (⟨_, h⟩ | h | ⟨_, h⟩ | h) <;> cases h
    · intro h; cases h
    · intro h; cases h
    · intro _ h0; rw [hs] at h0; cases h0
  | releaseExt inc s =>
    unfold releaseExt
    split
    · refine ⟨wf.extNodup.filter _, fun x hx => wf.extLtNext x (List.mem_filter.mp hx).1, wf.depNodup,
        ?_, wf.unclaimedZero, wf.claimedOne, ?_, wf.forcedStopGuard, ?_⟩
      · intro hp
        have ⟨he, hd, hs⟩ := wf.preOpenEmpty hp
        exact ⟨by simp [he], hd, hs⟩
      · intro hp
        have ⟨he, hd⟩ := wf.normalStopEmpty hp
        exact ⟨by simp [he], hd⟩
      · intro hq hc
        have ⟨he, hd⟩ := wf.quarantineNoLeasesAfterClaim hq hc
        exact ⟨by simp [he], hd⟩
    · exact wf
  | acquireDep h =>
    cases hp : g.phase <;> simp [acquireDep, hp] at h
    rcases h with ⟨hmem, rfl⟩
    have hs := wf.unclaimedZero (.inl hp)
    refine ⟨wf.extNodup, wf.extLtNext, List.nodup_cons.mpr ⟨hmem, wf.depNodup⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (h | h) <;> cases h
    · intro _; exact hs
    · rintro (⟨_, h⟩ | h | ⟨_, h⟩ | h) <;> cases h
    · intro h; cases h
    · intro h; cases h
    · intro _ h0; rw [hs] at h0; cases h0
  | releaseDep inc dep =>
    unfold releaseDep
    split
    · refine ⟨wf.extNodup, wf.extLtNext, wf.depNodup.filter _, ?_, wf.unclaimedZero, wf.claimedOne, ?_, ?_, ?_⟩
      · intro hp
        have ⟨he, hd, hs⟩ := wf.preOpenEmpty hp
        exact ⟨he, by simp [hd], hs⟩
      · intro hp
        have ⟨he, hd⟩ := wf.normalStopEmpty hp
        exact ⟨he, by simp [hd]⟩
      · intro hp
        have ⟨hpol, hd⟩ := wf.forcedStopGuard hp
        exact ⟨hpol, by simp [hd]⟩
      · intro hq hc
        have ⟨he, hd⟩ := wf.quarantineNoLeasesAfterClaim hq hc
        exact ⟨he, by simp [hd]⟩
    · exact wf
  | beginDrain h =>
    cases hp : g.phase <;> simp [beginDrain, hp] at h
    subst h
    have hs := wf.unclaimedZero (.inl hp)
    refine ⟨wf.extNodup, wf.extLtNext, wf.depNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (h | h) <;> cases h
    · intro _; exact hs
    · rintro (⟨_, h⟩ | h | ⟨_, h⟩ | h) <;> cases h
    · intro h; cases h
    · intro h; cases h
    · intro _ h0; rw [hs] at h0; cases h0
  | claimNormalStop h =>
    cases hp : g.phase <;> simp [claimNormalStop, hp] at h
    · rcases h with ⟨⟨he, hd⟩, rfl⟩
      have hs := wf.unclaimedZero (.inr (.inl ⟨_, hp⟩))
      refine ⟨wf.extNodup, wf.extLtNext, wf.depNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro (h | h) <;> cases h
      · rintro (h | ⟨_, h⟩ | h) <;> cases h
      · intro _; simp [hs]
      · intro _; exact ⟨he, hd⟩
      · intro h; cases h
      · intro _ _; exact ⟨he, hd⟩
    · rcases h with ⟨⟨he, hd⟩, rfl⟩
      have hs := wf.unclaimedZero (.inr (.inr hp))
      refine ⟨wf.extNodup, wf.extLtNext, wf.depNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro (h | h) <;> cases h
      · rintro (h | ⟨_, h⟩ | h) <;> cases h
      · intro _; simp [hs]
      · intro _; exact ⟨he, hd⟩
      · intro h; cases h
      · intro _ _; exact ⟨he, hd⟩
  | triggerTimeout h =>
    cases hp : g.phase <;> simp [triggerTimeout, hp] at h
    have hs := wf.unclaimedZero (.inr (.inl ⟨_, hp⟩))
    rcases h with ⟨_, hbr⟩
    split at hbr
    · rename_i hcond
      simp only [Option.some.injEq] at hbr
      subst hbr
      refine ⟨wf.extNodup, wf.extLtNext, wf.depNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro (h | h) <;> cases h
      · rintro (h | ⟨_, h⟩ | h) <;> cases h
      · intro _; simp [hs]
      · intro h; cases h
      · intro _; exact hcond
      · intro hq _; rw [hcond.1] at hq; cases hq
    · simp only [Option.some.injEq] at hbr
      subst hbr
      refine ⟨wf.extNodup, wf.extLtNext, wf.depNodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro (h | h) <;> cases h
      · intro _; exact hs
      · rintro (⟨_, h⟩ | h | ⟨_, h⟩ | h) <;> cases h
      · intro h; cases h
      · intro h; cases h
      · intro _ h0; rw [hs] at h0; cases h0
  | @completeStop _ out h =>
    cases hp : g.phase <;> simp [completeStop, hp] at h
    have hs := wf.claimedOne (.inl ⟨_, hp⟩)
    cases out with
    | confirmed =>
      simp only [Option.some.injEq] at h; subst h
      refine ⟨wf.extNodup, wf.extLtNext, wf.depNodup, ?_, ?_, ?_, ?_, ?_, wf.quarantineNoLeasesAfterClaim⟩
      · rintro (h | h) <;> cases h
      · rintro (h | ⟨_, h⟩ | h) <;> cases h
      · intro _; exact hs
      · intro h; cases h
      · intro h; cases h
    | failed err =>
      simp only [Option.some.injEq] at h; subst h
      refine ⟨wf.extNodup, wf.extLtNext, wf.depNodup, ?_, ?_, ?_, ?_, ?_, wf.quarantineNoLeasesAfterClaim⟩
      · rintro (h | h) <;> cases h
      · rintro (h | ⟨_, h⟩ | h) <;> cases h
      · intro _; exact hs
      · intro h; cases h
      · intro h; cases h
    | unknown =>
      simp only [Option.some.injEq] at h; subst h
      refine ⟨wf.extNodup, wf.extLtNext, wf.depNodup, ?_, ?_, ?_, ?_, ?_, wf.quarantineNoLeasesAfterClaim⟩
      · rintro (h | h) <;> cases h
      · rintro (h | ⟨_, h⟩ | h) <;> cases h
      · intro _; exact hs
      · intro h; cases h
      · intro h; cases h
  | resolveFault h =>
    cases hp : g.phase <;> simp [resolveFault, hp] at h
    · subst h
      have hs := wf.claimedOne (.inr (.inr (.inl ⟨_, hp⟩)))
      refine ⟨wf.extNodup, wf.extLtNext, wf.depNodup, ?_, ?_, ?_, ?_, ?_, wf.quarantineNoLeasesAfterClaim⟩
      · rintro (h | h) <;> cases h
      · rintro (h | ⟨_, h⟩ | h) <;> cases h
      · intro _; exact hs
      · intro h; cases h
      · intro h; cases h
    · subst h
      have hs := wf.claimedOne (.inr (.inr (.inr hp)))
      refine ⟨wf.extNodup, wf.extLtNext, wf.depNodup, ?_, ?_, ?_, ?_, ?_, wf.quarantineNoLeasesAfterClaim⟩
      · rintro (h | h) <;> cases h
      · rintro (h | ⟨_, h⟩ | h) <;> cases h
      · intro _; exact hs
      · intro h; cases h
      · intro h; cases h

/-- Reflexive-transitive reachability from `Gate.reserve`. -/
inductive Reachable (inc : InstId) (pol : TimeoutPolicy) : LeaseGate InstId StopErr → Prop where
  | init : Reachable inc pol (Gate.reserve inc pol)
  | step {g g'} : Reachable inc pol g → GateStep g g' → Reachable inc pol g'

theorem reachable_wf {inc : InstId} {pol : TimeoutPolicy} {g : LeaseGate InstId StopErr}
    (hr : Reachable inc pol g) : GateWF g := by
  induction hr with
  | init => exact reserve_wf inc pol
  | step _ st ih => exact gateStep_preserves_wf ih st

/-- Law 2: Admission closure — `acquireExt` and `acquireDep` are disabled whenever `phase ≠ .open`. -/
theorem admission_closed_of_ne_open {g : LeaseGate InstId StopErr} (hne : g.phase ≠ .open) (d : InstId) :
    acquireExt g = none ∧ acquireDep g d = none := by
  cases hp : g.phase <;> simp [acquireExt, acquireDep, hp] at hne ⊢

omit [DecidableEq InstId] in
/-- Law 3: Dependency-barrier safety — neither `claimNormalStop` nor forced `triggerTimeout`
can enter `.stopping` while `depLeases ≠ []`. -/
theorem stop_blocked_by_depLeases {g : LeaseGate InstId StopErr} (hne : g.depLeases ≠ []) :
    claimNormalStop g = none ∧
    ∀ now g', triggerTimeout g now = some g' → g'.phase = .quarantined ∧ g'.stopClaims = g.stopClaims := by
  have hemp : g.depLeases.isEmpty = false := by
    cases hd : g.depLeases with
    | nil => exact False.elim (hne hd)
    | cons _ _ => rfl
  constructor
  · cases hp : g.phase <;> simp [claimNormalStop, hp, hemp]
  · intro now g' ht
    cases hp : g.phase <;> simp [triggerTimeout, hp, hemp] at ht
    rcases ht with ⟨_, rfl⟩
    exact ⟨rfl, rfl⟩

omit [DecidableEq InstId] in
/-- Law 4: Strict no-use-after-close under `quarantine` policy. -/
theorem quarantine_strict_no_use_after_close {g : LeaseGate InstId StopErr}
    (wf : GateWF g) (hq : g.timeoutPolicy = .quarantine) (hc : g.stopClaims = 1) :
    g.extLeases = [] ∧ g.depLeases = [] :=
  wf.quarantineNoLeasesAfterClaim hq hc

omit [DecidableEq InstId] in
/-- Law 5: At-most-once stop claim (`stopClaims ≤ 1` and exact phase characterization). -/
theorem at_most_once_stop_claim {g : LeaseGate InstId StopErr} (wf : GateWF g) :
    g.stopClaims ≤ 1 ∧
    (g.stopClaims = 1 ↔
      (∃ f, g.phase = .stopping f) ∨ g.phase = .closed ∨
      (∃ e, g.phase = .stopFailed e) ∨ g.phase = .stopUnknown) := by
  cases hp : g.phase with
  | reserved =>
    have h0 := (wf.preOpenEmpty (.inl hp)).2.2
    simp [h0]
  | abortedNoAlloc =>
    have h0 := (wf.preOpenEmpty (.inr hp)).2.2
    simp [h0]
  | «open» =>
    have h0 := wf.unclaimedZero (.inl hp)
    simp [h0]
  | draining dl =>
    have h0 := wf.unclaimedZero (.inr (.inl ⟨dl, hp⟩))
    simp [h0]
  | quarantined =>
    have h0 := wf.unclaimedZero (.inr (.inr hp))
    simp [h0]
  | stopping f =>
    have h1 := wf.claimedOne (.inl ⟨f, hp⟩)
    simp [h1]
  | closed =>
    have h1 := wf.claimedOne (.inr (.inl hp))
    simp [h1]
  | stopFailed e =>
    have h1 := wf.claimedOne (.inr (.inr (.inl ⟨e, hp⟩)))
    simp [h1]
  | stopUnknown =>
    have h1 := wf.claimedOne (.inr (.inr (.inr hp)))
    simp [h1]

/-- Law 6a: Stale-incarnation and absent-token `releaseExt` are safe no-ops. -/
theorem releaseExt_stale_or_absent_noop (g : LeaseGate InstId StopErr) (inc : InstId) (s : Nat)
    (h : inc ≠ g.incarnation ∨ s ∉ g.extLeases) : releaseExt g inc s = g := by
  unfold releaseExt
  rcases h with hne | hnot
  · simp [beq_false_of_ne hne]
  · simp [hnot]

private theorem releaseExt_eq_filter (g : LeaseGate InstId StopErr) (inc : InstId) (s : Nat) :
    releaseExt g inc s =
      if inc = g.incarnation then { g with extLeases := g.extLeases.filter (· != s) } else g := by
  unfold releaseExt
  by_cases hinc : inc = g.incarnation
  · subst hinc
    by_cases hmem : s ∈ g.extLeases
    · simp [hmem]
    · simp only [beq_self_eq_true, hmem, decide_false, Bool.and_false, ↓reduceIte]
      have hf : g.extLeases.filter (· != s) = g.extLeases := by
        apply List.filter_eq_self.mpr
        intro x hx
        exact bne_iff_ne.mpr (fun eq => hmem (eq ▸ hx))
      cases g; simp [hf]
  · simp [beq_false_of_ne hinc, hinc]

private theorem releaseDep_eq_filter (g : LeaseGate InstId StopErr) (inc d : InstId) :
    releaseDep g inc d =
      if inc = g.incarnation then { g with depLeases := g.depLeases.filter (· != d) } else g := by
  unfold releaseDep
  by_cases hinc : inc = g.incarnation
  · subst hinc
    by_cases hmem : d ∈ g.depLeases
    · simp [hmem]
    · simp only [beq_self_eq_true, hmem, decide_false, Bool.and_false, ↓reduceIte]
      have hf : g.depLeases.filter (· != d) = g.depLeases := by
        apply List.filter_eq_self.mpr
        intro x hx
        exact bne_iff_ne.mpr (fun eq => hmem (eq ▸ hx))
      cases g; simp [hf]
  · simp [beq_false_of_ne hinc, hinc]

/-- Law 6b: Concurrent `releaseExt` operations commute identically. -/
theorem releaseExt_commute (g : LeaseGate InstId StopErr) (inc₁ inc₂ : InstId) (s₁ s₂ : Nat) :
    releaseExt (releaseExt g inc₁ s₁) inc₂ s₂ = releaseExt (releaseExt g inc₂ s₂) inc₁ s₁ := by
  rw [releaseExt_eq_filter, releaseExt_eq_filter]
  by_cases h1 : inc₁ = g.incarnation <;> by_cases h2 : inc₂ = g.incarnation
  · simp only [h1, h2, ↓reduceIte]
    rw [releaseExt_eq_filter, releaseExt_eq_filter]
    simp only [↓reduceIte, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro x _; simp [Bool.and_comm]
  · simp only [h1, h2, ↓reduceIte]
    rw [releaseExt_eq_filter, releaseExt_eq_filter]
    simp [h2]
  · simp only [h1, h2, ↓reduceIte]
    rw [releaseExt_eq_filter, releaseExt_eq_filter]
    simp [h1]
  · simp only [h1, h2, ↓reduceIte]
    rw [releaseExt_eq_filter, releaseExt_eq_filter]
    simp [h1, h2]

/-- Law 6c: Concurrent `releaseDep` operations commute identically. -/
theorem releaseDep_commute (g : LeaseGate InstId StopErr) (inc₁ inc₂ d₁ d₂ : InstId) :
    releaseDep (releaseDep g inc₁ d₁) inc₂ d₂ = releaseDep (releaseDep g inc₂ d₂) inc₁ d₁ := by
  rw [releaseDep_eq_filter, releaseDep_eq_filter]
  by_cases h1 : inc₁ = g.incarnation <;> by_cases h2 : inc₂ = g.incarnation
  · simp only [h1, h2, ↓reduceIte]
    rw [releaseDep_eq_filter, releaseDep_eq_filter]
    simp only [↓reduceIte, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro x _; simp [Bool.and_comm]
  · simp only [h1, h2, ↓reduceIte]
    rw [releaseDep_eq_filter, releaseDep_eq_filter]
    simp [h2]
  · simp only [h1, h2, ↓reduceIte]
    rw [releaseDep_eq_filter, releaseDep_eq_filter]
    simp [h1]
  · simp only [h1, h2, ↓reduceIte]
    rw [releaseDep_eq_filter, releaseDep_eq_filter]
    simp [h1, h2]

/-- Law 7: Strict transition-count measure decrease across EVERY draining/quarantined/stopping
progress transition, including quarantine (`e+d+3 → e+d+2`), forced timeout (`e+3 → e+1`),
late `releaseExt` inside `.stopping true` (`e+1 → e`), and `completeStop` (`e+1 → 0`)! -/
theorem drainSteps_decreases_releaseExt {g : LeaseGate InstId StopErr} {s : Nat}
    (hph : (∃ dl, g.phase = .draining dl) ∨ g.phase = .quarantined ∨ (∃ f, g.phase = .stopping f))
    (hmem : s ∈ g.extLeases) :
    drainSteps (releaseExt g g.incarnation s) < drainSteps g := by
  have hlt : (g.extLeases.filter (· != s)).length < g.extLeases.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨s, hmem, by simp⟩
  rw [releaseExt_eq_filter]
  simp only [↓reduceIte]
  rcases hph with ⟨dl, hp⟩ | hp | ⟨f, hp⟩ <;> simp [drainSteps, hp] <;> omega

theorem drainSteps_decreases_releaseDep {g : LeaseGate InstId StopErr} {d : InstId}
    (hph : (∃ dl, g.phase = .draining dl) ∨ g.phase = .quarantined)
    (hmem : d ∈ g.depLeases) :
    drainSteps (releaseDep g g.incarnation d) < drainSteps g := by
  have hlt : (g.depLeases.filter (· != d)).length < g.depLeases.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨d, hmem, by simp⟩
  rw [releaseDep_eq_filter]
  simp only [↓reduceIte]
  rcases hph with ⟨dl, hp⟩ | hp <;> simp [drainSteps, hp] <;> omega

omit [DecidableEq InstId] in
theorem drainSteps_decreases_claimNormalStop {g g' : LeaseGate InstId StopErr}
    (h : claimNormalStop g = some g') : drainSteps g' < drainSteps g := by
  cases hp : g.phase <;> simp [claimNormalStop, hp] at h
  · rcases h with ⟨⟨he, hd⟩, rfl⟩
    simp [drainSteps, hp, he, hd]
  · rcases h with ⟨⟨he, hd⟩, rfl⟩
    simp [drainSteps, hp, he, hd]

omit [DecidableEq InstId] in
theorem drainSteps_decreases_triggerTimeout {g g' : LeaseGate InstId StopErr} {now : Nat}
    (h : triggerTimeout g now = some g') : drainSteps g' < drainSteps g := by
  cases hp : g.phase <;> simp [triggerTimeout, hp] at h
  rcases h with ⟨_, hbr⟩
  cases hcond : (g.timeoutPolicy == .forceDestroy && g.depLeases.isEmpty) with
  | true =>
    simp only [hcond, ↓reduceIte, Option.some.injEq] at hbr
    subst hbr; simp [drainSteps, hp]; omega
  | false =>
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hbr
    subst hbr; simp [drainSteps, hp]

omit [DecidableEq InstId] in
theorem drainSteps_decreases_completeStop {g g' : LeaseGate InstId StopErr} {out : StopOutcome StopErr}
    (h : completeStop g out = some g') : drainSteps g' < drainSteps g := by
  cases hp : g.phase <;> simp [completeStop, hp] at h
  cases out <;> simp only [Option.some.injEq] at h <;> subst h <;> simp [drainSteps, hp]

end Transitions

end CordisHost.Drain

run_cmd Cordis.AxiomAudit.check `CordisHost.Drain
