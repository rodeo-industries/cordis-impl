import Soundness
import Cordis.AxiomAudit

namespace CordisClojure
open Cordis Cordis.Repairs
variable {V : Type}

private theorem resident {s : Rows V} {a f} (h : registry s a = some f) :
    ∃ r, s a = some r ∧ r.bare = f := Option.map_eq_some_iff.mp h

private theorem insertable_of_spec {s : Rows V} {a d parent}
    (h : Calculus.Insertable (registry s) a d parent) : insertable s a d := by
  refine ⟨(eraseRows_some ..).mp h.1, ?_⟩
  intro b r found k
  simpa only [registry_at found, Row.bare] using h.2.2 b k

private theorem inactive_phase {r : Row V} (h : r.bare.phase = .inactive) : r.phase = .inactive := by
  cases phase : r.phase <;> simp_all [Row.bare, barePhase]

private theorem removable_of_spec {s : Rows V} {a} (h : Calculus.Removable (registry s) a) :
    ∃ r, s a = some r ∧ removable s a r := by
  cases found : s a with
  | none => simp [Calculus.Removable, registry, found] at h
  | some r =>
    simp only [Calculus.Removable, registry_at found] at h
    obtain ⟨retired, phase, clear, leaf⟩ := h
    refine ⟨r, rfl, retired, inactive_phase phase, clear, ?_⟩
    intro b child present
    simpa only [registry_at present, Row.bare] using leaf b

/-- A Cordis stage fixes a draw only when it creates a child. Recover that
    witness and the exact result of the corresponding source action. -/
private theorem lift_landing {p : Program V} {s : State V} (wi : WellIndexed s) {a pc row after token next}
    (found : s.rows a = some row) (n : Nat)
    (h : Stages.Land p a pc (registry s.rows) after token next) :
    ∃ draw hit, SourceLanding p s a pc row n draw hit ∧
      registry hit.rows = after ∧ hit.undo = token ∧ hit.next = next := by
  cases h with
  | unit _ _ _ action => exact ⟨none, _, (source_landing_iff wi found).mpr (.unit action), rfl, rfl, rfl⟩
  | provide _ _ _ f k x action present permit clear =>
    have same := Option.some.inj ((registry_at found).symm.trans present)
    subst f
    exact ⟨none, _, (source_landing_iff wi found).mpr (.provide row k x action found permit clear),
      registry_write .., rfl, rfl⟩
  | operate _ _ _ k run b old new inv result action located ok =>
    rw [← location_spec] at located
    exact ⟨none, _, (source_landing_iff wi found).mpr (.operate k run b old new inv result action located ok),
      registry_write .., rfl, rfl⟩
  | instantiate _ _ _ d child action room =>
    exact ⟨some child, _, (source_landing_iff wi found).mpr
      (.instantiate d child action rfl (by simp [found]) (insertable_of_spec room)), registry_plant .., rfl, rfl⟩

private theorem reloading_phase {r : Row V} {pc acc v} (h : r.bare.phase = .reloading pc acc v) :
    r.phase = .reloading r.pc r.stack r.view ∧ r.pc = pc ∧ r.stack.map (·.token) = acc ∧ r.view = v := by
  cases phase : r.phase <;> simp_all [Row.bare, barePhase, Row.pc, Row.stack, Row.view,
    Calculus.Phase.accumulator, Calculus.Phase.committed]

private theorem active_phase {r : Row V} {acc v} (h : r.bare.phase = .active acc v) :
    r.phase = .active r.stack r.view ∧ r.stack.map (·.token) = acc ∧ r.view = v := by
  cases phase : r.phase <;> simp_all [Row.bare, barePhase, Row.stack, Row.view,
    Calculus.Phase.accumulator, Calculus.Phase.committed]

private theorem unloading_phase {r : Row V} {acc v} (h : r.bare.phase = .unloading acc v) :
    r.phase = .unloading r.stack r.view := by
  cases phase : r.phase <;> simp_all [Row.bare, barePhase, Row.stack, Row.view,
    Calculus.Phase.accumulator, Calculus.Phase.committed]

private theorem target_iff {s : Rows V} {a r v} (found : s a = some r) :
    sourceTarget s r v ↔ Calculus.Target (registry s) a v := (reflected_target ..).trans (target_spec found)

/-- Supply the witnesses of a guarded transition as the arguments of a
    source command. Both alternatives of Cordis Divert are possible. -/
private theorem lift_transition {p : Program V} {s : State V} (wi : WellIndexed s) {e after} (n : Nat)
    (h : GuardedSuffix.Transition p (notes s.rows) e (registry s.rows) after) :
    ∃ cmd t, cmd.event = e ∧ SourceMove p s n cmd t ∧ registry t.rows = after := by
  cases e with
  | command cmd =>
    obtain ⟨allowed, rfl⟩ := h
    cases cmd with
    | insert a d =>
      exact ⟨.insert a d, _, rfl, ⟨(reflected_insertable wi ..).mpr (insertable_of_spec allowed), rfl⟩,
        registry_plant ..⟩
    | retire a =>
      have live : s.rows a ≠ none := fun absent => allowed ((eraseRows_some ..).mpr absent)
      obtain ⟨row, found⟩ := Option.ne_none_iff_exists'.mp live
      exact ⟨.retire a, _, rfl, ⟨row, found, rfl⟩, registry_retire ..⟩
    | remove a =>
      obtain ⟨row, found, ready⟩ := removable_of_spec allowed
      exact ⟨.remove a, _, rfl, ⟨row, found, (reflected_removable wi ..).mpr ready, rfl⟩, registry_erase ..⟩
  | lifecycle kind a =>
    cases kind with
    | begin =>
      cases h with
      | begin _ _ f v present phase _ target =>
        obtain ⟨r, found, rfl⟩ := resident present
        exact ⟨.begin a v, _, rfl, ⟨r, found, ⟨inactive_phase phase, trivial, (target_iff found).mpr target⟩, rfl⟩,
          registry_control ..⟩
    | iter =>
      cases h with
      | iter _ _ _ f pc acc v token next present phase target land =>
        obtain ⟨r, found, rfl⟩ := resident present
        obtain ⟨reloading, rfl, rfl, rfl⟩ := reloading_phase phase
        obtain ⟨draw, hit, stage, result, undo, cont⟩ := lift_landing wi found n land
        refine ⟨.iter a draw, _, rfl, ⟨r, found, ⟨reloading, (target_iff found).mpr target⟩, hit, stage,
          by simp [cont], rfl⟩, ?_⟩
        simp [sourceLanded, controlState, barePhase, Hit.rows] at result ⊢
        simp [result, undo, cont]
    | finish =>
      cases h with
      | finish _ _ _ f pc acc v token present phase target land =>
        obtain ⟨r, found, rfl⟩ := resident present
        obtain ⟨reloading, rfl, rfl, rfl⟩ := reloading_phase phase
        obtain ⟨draw, hit, stage, result, undo, cont⟩ := lift_landing wi found n land
        refine ⟨.finish a draw, _, rfl, ⟨r, found, ⟨reloading, (target_iff found).mpr target⟩, hit, stage, cont, rfl⟩, ?_⟩
        simp [sourceLanded, controlState, barePhase, Hit.rows] at result ⊢
        simp [result, undo]
    | divert =>
      cases h with
      | divert _ _ _ f pc acc v tail present phase stale choice =>
        obtain ⟨r, found, rfl⟩ := resident present
        obtain ⟨reloading, rfl, rfl, rfl⟩ := reloading_phase phase
        have disabled : ¬ sourceTarget s.rows r r.view := fun target => stale ((target_iff found).mp target)
        rcases choice with ⟨rfl, rfl⟩ | ⟨token, next, land, rfl⟩
        · exact ⟨.divert a, _, rfl, ⟨r, found, ⟨reloading, disabled⟩, rfl⟩, registry_control ..⟩
        · obtain ⟨draw, hit, stage, result, undo, _⟩ := lift_landing wi found n land
          refine ⟨.divertLand a draw, _, rfl, ⟨r, found, ⟨reloading, disabled⟩, hit, stage, rfl⟩, ?_⟩
          simp [sourceLanded, controlState, barePhase, Hit.rows] at result ⊢
          simp [result, undo]
    | leave =>
      cases h with
      | leave _ _ f acc v present phase stale =>
        obtain ⟨r, found, rfl⟩ := resident present
        obtain ⟨active, rfl, rfl⟩ := active_phase phase
        exact ⟨.leave a, _, rfl, ⟨r, found, ⟨active, fun target => stale ((target_iff found).mp target)⟩, rfl⟩,
          registry_control ..⟩
    | unload =>
      obtain ⟨f, v, present, phase, free, rfl⟩ := h
      obtain ⟨r, found, rfl⟩ := resident present
      have unrelied : ¬ sourceRelied s a := fun used => free ((relied_spec s.rows a).mp ((reflected_relied wi ..).mp used))
      refine ⟨.unload a, _, rfl, ⟨r, found, ⟨unloading_phase phase, unrelied⟩, rfl⟩, ?_⟩
      simp [unloadState, registry_control, rewind_registry, barePhase, notes, stackAt, Row.stack, found]

/-- At a typed well-indexed cut, a Cordis event and its full successor occur exactly
    when a reflected command with that event yields that registry and those notes. -/
theorem guarded_step_iff {p : Program V} {s : State V} (wi : WellIndexed s) {e n after recorded} :
    GuardedSuffix.Step p e n (registry s.rows) (notes s.rows) after recorded ↔
      ∃ cmd t, cmd.event = e ∧ SourceMove p s n cmd t ∧ registry t.rows = after ∧ notes t.rows = recorded := by
  constructor
  · rintro ⟨transition, rfl⟩
    obtain ⟨cmd, t, rfl, move, rfl⟩ := lift_transition wi n transition
    exact ⟨cmd, t, rfl, move, rfl, (source_step wi move).2.2⟩
  · rintro ⟨cmd, t, rfl, move, rfl, rfl⟩
    exact (source_step wi move).2

end CordisClojure

run_cmd Cordis.AxiomAudit.check `CordisClojure #[`Storage, `Captures, `Landing, `Source, `Bridge, `Soundness, `Exactness]
