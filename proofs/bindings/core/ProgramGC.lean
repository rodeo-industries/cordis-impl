import Exactness
import CordisHost.Program

/-!
Bridge from dynamic per-branch stage compilation and reachability-based stage
reclamation (`compile-stages` + `gc-stages` in `cordis.registry`) to the verified
Clojure kernel (`CordisClojure.SourceMove` / `GuardedHistory.Trace` over a fixed
total union program).
-/
namespace CordisClojure

open Cordis Cordis.Repairs CordisHost.Program

variable {V : Type}

/-- Live-program landing semantics matching Clojure `cordis.core/landing`:
a landing requires the instruction at `pc` to be defined in the current live map `lp`
(a missing label disables the landing) and then executes `SourceLanding` on any total
program agreeing with `lp` at `pc`. -/
def LiveLanding (lp : LiveProgram Id Id V Id Unit) (s : State V) (a pc : Id) (row : Row V)
    (n : Nat) (draw : Option Id) (hit : Hit V) : Prop :=
  ∃ instr, lp pc = some instr ∧
    ∃ p : Program V, p pc = instr ∧ SourceLanding p s a pc row n draw hit

/-- Live-program command transition matching Clojure `cordis.core/step` against the
host's dynamic `:program` map `lp`. -/
def LiveMove (lp : LiveProgram Id Id V Id Unit) (s : State V) (n : Nat) : Command → State V → Prop
  | .insert a d, t => sourceInsertable s a d ∧ t = plantState s a d none n
  | .retire a, t => ∃ row, s.rows a = some row ∧ t = retireState s a
  | .remove a, t => ∃ row, s.rows a = some row ∧ sourceRemovable s a row ∧ t = eraseState s a row
  | .begin a v, t => ∃ row, s.rows a = some row ∧
      (row.phase = .inactive ∧ True ∧ sourceTarget s.rows row v) ∧
      t = beginState s a row v
  | .iter a draw, t => ∃ row, s.rows a = some row ∧
      (row.phase = .reloading row.pc row.stack row.view ∧ sourceTarget s.rows row row.view) ∧
      ∃ hit, LiveLanding lp s a row.pc row n draw hit ∧ hit.next ≠ none ∧
        t = sourceLanded hit a row n .reloading
  | .finish a draw, t => ∃ row, s.rows a = some row ∧
      (row.phase = .reloading row.pc row.stack row.view ∧ sourceTarget s.rows row row.view) ∧
      ∃ hit, LiveLanding lp s a row.pc row n draw hit ∧ hit.next = none ∧
        t = sourceLanded hit a row n .active
  | .divert a, t => ∃ row, s.rows a = some row ∧
      (row.phase = .reloading row.pc row.stack row.view ∧ ¬ sourceTarget s.rows row row.view) ∧
      t = controlState s a (.unloading row.stack row.view)
  | .divertLand a draw, t => ∃ row, s.rows a = some row ∧
      (row.phase = .reloading row.pc row.stack row.view ∧ ¬ sourceTarget s.rows row row.view) ∧
      ∃ hit, LiveLanding lp s a row.pc row n draw hit ∧
        t = sourceLanded hit a row n .unloading
  | .leave a, t => ∃ row, s.rows a = some row ∧
      (row.phase = .active row.stack row.view ∧ ¬ sourceTarget s.rows row row.view) ∧
      t = controlState s a (.unloading row.stack row.view)
  | .unload a, t => ∃ row, s.rows a = some row ∧
      (row.phase = .unloading row.stack row.view ∧ ¬ sourceRelied s a) ∧
      t = unloadState s (sourceRewind s.rows row.stack) a row row.view

private theorem source_landing_congr {p q : Program V} {s a pc row n draw hit}
    (eq : p pc = q pc) (h : SourceLanding p s a pc row n draw hit) :
    SourceLanding q s a pc row n draw hit := by
  unfold SourceLanding at h ⊢
  rw [← eq]
  exact h

private theorem liveLanding_iff_union {lp : LiveProgram Id Id V Id Unit} {union : Program V}
    {s a pc row n draw hit}
    (ag : AgreesWith lp union) (defPc : (lp pc).isSome) :
    LiveLanding lp s a pc row n draw hit ↔ SourceLanding union s a pc row n draw hit := by
  obtain ⟨instr, atPc⟩ := Option.isSome_iff_exists.mp defPc
  have uEq : union pc = instr := ag pc instr atPc
  constructor
  · rintro ⟨instr', atPc', p, pEq, land⟩
    have same : instr' = instr := Option.some.inj (atPc'.symm.trans atPc)
    exact source_landing_congr (pEq.trans (same.trans uEq.symm)) land
  · intro land
    exact ⟨instr, atPc, union, uEq, land⟩

private theorem seed_of_reloading {s : Rows V} {a : Id} {row : Row V}
    (found : s a = some row)
    (loading : row.phase = .reloading row.pc row.stack row.view) :
    Seed (registry s) row.pc := by
  refine ⟨a, row.bare, registry_at found, .inr ⟨row.pc, row.stack.map (·.token), row.view, ?_, rfl⟩⟩
  simp [Row.bare, loading, barePhase]

/-- One-command exact equivalence between the host's live partial program `lp` and any
fixed total union program `union` agreeing with `lp` on live instructions: the exact same
command, draw, stamp, and starting rows have identical enabledness and successor rows. -/
theorem liveMove_iff_sourceMove {lp : LiveProgram Id Id V Id Unit} {union : Program V}
    {s t : State V} {n : Nat} {cmd : Command}
    (ag : AgreesWith lp union) (closed : ClosedFrom lp (Seed (registry s.rows))) :
    LiveMove lp s n cmd t ↔ SourceMove union s n cmd t := by
  cases cmd <;> simp only [LiveMove, SourceMove]
  case iter a draw =>
    refine exists_congr fun row => and_congr_right fun found => and_congr_right fun h => ?_
    have defPc := closed row.pc (.base (seed_of_reloading found h.1))
    exact exists_congr fun hit => and_congr_left fun _ => liveLanding_iff_union ag defPc
  case finish a draw =>
    refine exists_congr fun row => and_congr_right fun found => and_congr_right fun h => ?_
    have defPc := closed row.pc (.base (seed_of_reloading found h.1))
    exact exists_congr fun hit => and_congr_left fun _ => liveLanding_iff_union ag defPc
  case divertLand a draw =>
    refine exists_congr fun row => and_congr_right fun found => and_congr_right fun h => ?_
    have defPc := closed row.pc (.base (seed_of_reloading found h.1))
    exact exists_congr fun hit => and_congr_left fun _ => liveLanding_iff_union ag defPc

private theorem seed_of_edit {s : Rows V} {a : Id} (f : Row V → Row V)
    (sameEntry : ∀ r, (f r).component.entry = r.component.entry)
    (keepPhase : ∀ r pc acc v, (f r).phase = .reloading pc acc v →
      ∃ pc' acc' v', r.phase = .reloading pc' acc' v' ∧ pc' = pc)
    {c : Id} (hs : Seed (registry (edit s a f)) c) : Seed (registry s) c := by
  obtain ⟨q, fib, atQ, hc⟩ := hs
  by_cases eq : q = a
  · subst q
    cases found : s a with
    | none => simp [registry, edit, setAt, found] at atQ
    | some r =>
      simp only [registry, edit, setAt, ite_true, found, Option.map_some] at atQ
      have hf : (f r).bare = fib := Option.some.inj atQ
      subst hf
      rcases hc with hEntry | ⟨pc, acc, v, hPhase, rfl⟩
      · exact ⟨a, r.bare, registry_at found, .inl (by simpa [Row.bare, sameEntry] using hEntry)⟩
      · cases fp : (f r).phase <;> simp [Row.bare, barePhase, fp] at hPhase
        obtain ⟨rfl, _, _⟩ := hPhase
        obtain ⟨pc', acc', v', rp, rfl⟩ := keepPhase r _ _ _ fp
        exact ⟨a, r.bare, registry_at found,
          .inr ⟨pc', acc'.map (·.token), v', by simp [Row.bare, rp, barePhase], rfl⟩⟩
  · simp only [registry, edit, setAt, if_neg eq] at atQ
    exact ⟨q, fib, atQ, hc⟩

private theorem seed_of_erase {s : Rows V} {a c : Id}
    (hs : Seed (registry (erase s a)) c) : Seed (registry s) c := by
  obtain ⟨q, fib, atQ, hc⟩ := hs
  by_cases eq : q = a
  · subst eq; simp [registry, erase, setAt] at atQ
  · simp only [registry, erase, setAt, if_neg eq] at atQ
    exact ⟨q, fib, atQ, hc⟩

private theorem seed_of_retire {s : Rows V} {a c : Id}
    (hs : Seed (registry (retire s a)) c) : Seed (registry s) c :=
  seed_of_edit (fun r => { r with retired := true }) (fun _ => rfl)
    (fun _ pc acc v h => ⟨pc, acc, v, h, rfl⟩) hs

private theorem seed_of_write {s : Rows V} {a k c : Id} {v : Option V}
    (hs : Seed (registry (write s a k v)) c) : Seed (registry s) c :=
  seed_of_edit (fun r => { r with table := setAt r.table k v }) (fun _ => rfl)
    (fun _ pc acc vw h => ⟨pc, acc, vw, h, rfl⟩) hs

private theorem seed_of_operateUndo {s : Rows V} {a k c : Id} {inv : V → V}
    (hs : Seed (registry (operateUndo s a k inv)) c) : Seed (registry s) c :=
  seed_of_edit (fun r => { r with table := setAt r.table k ((r.table k).map inv) }) (fun _ => rfl)
    (fun _ pc acc vw h => ⟨pc, acc, vw, h, rfl⟩) hs

private theorem seed_of_control_nonreloading {s : Rows V} {a : Id} {ph : Phase V}
    (notRel : ∀ pc acc v, ph ≠ .reloading pc acc v) {c : Id}
    (hs : Seed (registry (control s a ph)) c) : Seed (registry s) c :=
  seed_of_edit (fun r => { r with phase := ph }) (fun _ => rfl)
    (fun _ pc acc v h => False.elim (notRel pc acc v h)) hs

private theorem seed_of_recover {s : Rows V} {cap : Capture V} {c : Id}
    (hs : Seed (registry (recover s cap)) c) : Seed (registry s) c := by
  rcases cap with ⟨tok, idx⟩
  cases tok with
  | unit => exact hs
  | restrict a k => exact seed_of_write hs
  | operate a k inv => exact seed_of_operateUndo hs
  | retire a =>
    simp only [recover] at hs
    split at hs
    · exact seed_of_retire hs
    · exact hs

private theorem seed_of_rewind {s : Rows V} {word : List (Capture V)} {c : Id}
    (hs : Seed (registry (rewind s word)) c) : Seed (registry s) c := by
  induction word generalizing s with
  | nil => exact hs
  | cons cap tail ih => exact seed_of_recover (ih hs)

private theorem seed_of_landing {lp : LiveProgram Id Id V Id Unit} {union : Program V}
    {s : State V} (wi : WellIndexed s) {a pc : Id} {row : Row V} {n : Nat} {draw : Option Id} {hit : Hit V}
    (found : s.rows a = some row)
    (atPc : lp pc = some (union pc))
    (hrPc : Reachable lp (Seed (registry s.rows)) pc)
    (land : SourceLanding union s a pc row n draw hit) :
    (∀ c, Seed (registry hit.rows) c → Reachable lp (Seed (registry s.rows)) c) ∧
    (∀ nextPc, hit.next = some nextPc → Reachable lp (Seed (registry s.rows)) nextPc) := by
  have native := source_landing wi found land
  cases native with
  | unit _ =>
    refine ⟨fun _ hc => .base hc, fun nextPc hnext => .edge hrPc ⟨union pc, atPc, .inl ⟨.unit, hnext⟩⟩⟩
  | provide r k x _ _ _ _ =>
    refine ⟨fun _ hc => .base (seed_of_write hc),
            fun nextPc hnext => .edge hrPc ⟨union pc, atPc, .inl ⟨.value x, hnext⟩⟩⟩
  | operate k run b old new inv outcome _ _ _ =>
    refine ⟨fun _ hc => .base (seed_of_write hc),
            fun nextPc hnext => .edge hrPc ⟨union pc, atPc, .inl ⟨.value outcome, hnext⟩⟩⟩
  | instantiate d child act _ _ _ =>
    refine ⟨?_, fun nextPc hnext => .edge hrPc ⟨union pc, atPc, .inl ⟨.child child, hnext⟩⟩⟩
    intro c hc
    obtain ⟨q, fib, atQ, hq⟩ := hc
    by_cases eq : q = child
    · subst eq
      simp only [Hit.rows, plantState, registry, plant, setAt, ite_true, Option.map_some] at atQ
      have hf : ({ birth := n, component := d, parent := some a, table := fun _ => none,
                   retired := false, phase := .inactive } : Row V).bare = fib := Option.some.inj atQ
      subst hf
      rcases hq with hEntry | ⟨_, _, _, hPh, _⟩
      · exact .edge hrPc ⟨union pc, atPc, .inr ⟨d, act, hEntry⟩⟩
      · simp [Row.bare, barePhase] at hPh
    · simp only [Hit.rows, plantState, registry, plant, setAt, if_neg eq] at atQ
      exact .base ⟨q, fib, atQ, hq⟩

private theorem seed_of_sourceLanded {lp : LiveProgram Id Id V Id Unit} {union : Program V}
    {s : State V} (wi : WellIndexed s) {a : Id} {row : Row V} {n : Nat} {draw : Option Id} {hit : Hit V}
    {lpPhase : LandPhase}
    (ag : AgreesWith lp union) (found : s.rows a = some row)
    (loading : row.phase = .reloading row.pc row.stack row.view)
    (closed : ClosedFrom lp (Seed (registry s.rows)))
    (land : SourceLanding union s a row.pc row n draw hit)
    (nextDef : lpPhase = .reloading → hit.next ≠ none)
    {c : Id} (hs : Seed (registry (sourceLanded hit a row n lpPhase).rows) c) :
    Reachable lp (Seed (registry s.rows)) c := by
  have hrPc : Reachable lp (Seed (registry s.rows)) row.pc := .base (seed_of_reloading found loading)
  have atPc : lp row.pc = some (union row.pc) := lookup_eq_union ag closed hrPc
  obtain ⟨hRows, hNext⟩ := seed_of_landing wi found atPc hrPc land
  unfold sourceLanded controlState at hs
  obtain ⟨q, fib, atQ, hq⟩ := hs
  by_cases eq : q = a
  · subst eq
    cases found' : hit.state.rows q with
    | none => simp [registry, control, edit, setAt, found'] at atQ
    | some r =>
      simp only [registry, control, edit, setAt, ite_true, found', Option.map_some] at atQ
      have hf := Option.some.inj atQ
      subst hf
      rcases hq with hEntry | ⟨pc', acc', v', hPh, rfl⟩
      · exact hRows c ⟨q, r.bare, registry_at found', .inl hEntry⟩
      · cases lpPhase with
        | reloading =>
          obtain ⟨nextPc, hnext⟩ := Option.ne_none_iff_exists'.mp (nextDef rfl)
          simp [Row.bare, barePhase, hnext] at hPh
          obtain ⟨rfl, _, _⟩ := hPh
          exact hNext nextPc hnext
        | active => simp [Row.bare, barePhase] at hPh
        | unloading => simp [Row.bare, barePhase] at hPh
  · simp only [registry, control, edit, setAt, if_neg eq] at atQ
    exact hRows c ⟨q, fib, atQ, hq⟩

/-- Every kernel command preserves closedness of the live program (provided root
insertions supply a closed entry). -/
theorem liveMove_preserves_closedFrom {lp : LiveProgram Id Id V Id Unit} {union : Program V}
    {s t : State V} (wi : WellIndexed s) {n : Nat} {cmd : Command}
    (ag : AgreesWith lp union) (closed : ClosedFrom lp (Seed (registry s.rows)))
    (insertClosed : ∀ a d, cmd = .insert a d → ClosedFrom lp (fun c => c = d.entry))
    (move : LiveMove lp s n cmd t) :
    ClosedFrom lp (Seed (registry t.rows)) := by
  have smove := (liveMove_iff_sourceMove ag closed).mp move
  cases cmd with
  | insert a d =>
    obtain ⟨_, rfl⟩ := smove
    apply closedFrom_subset _ (closedFrom_union closed (insertClosed a d rfl))
    intro c hc
    obtain ⟨q, fib, atQ, hq⟩ := hc
    by_cases eq : q = a
    · subst eq
      simp only [plantState, registry, plant, setAt, ite_true, Option.map_some] at atQ
      have hf := Option.some.inj atQ
      subst hf
      rcases hq with hEntry | ⟨_, _, _, hPh, _⟩
      · exact .base (.inr hEntry.symm)
      · simp [Row.bare, barePhase] at hPh
    · simp only [plantState, registry, plant, setAt, if_neg eq] at atQ
      exact .base (.inl ⟨q, fib, atQ, hq⟩)
  | retire a =>
    obtain ⟨_, _, rfl⟩ := smove
    exact closedFrom_subset (fun _ hc => .base (seed_of_retire hc)) closed
  | remove a =>
    obtain ⟨_, _, _, rfl⟩ := smove
    exact closedFrom_subset (fun _ hc => .base (seed_of_erase hc)) closed
  | begin a v =>
    obtain ⟨row, found, _, rfl⟩ := smove
    apply closedFrom_subset _ closed
    intro c hc
    obtain ⟨q, fib, atQ, hq⟩ := hc
    by_cases eq : q = a
    · subst eq
      simp only [beginState, registry, control, edit, setAt, ite_true, found, Option.map_some] at atQ
      have hf := Option.some.inj atQ
      subst hf
      rcases hq with hEntry | ⟨pc', _, _, hPh, rfl⟩
      · exact .base ⟨q, row.bare, registry_at found, .inl hEntry⟩
      · simp [Row.bare, barePhase] at hPh
        obtain ⟨rfl, _, _⟩ := hPh
        exact .base ⟨q, row.bare, registry_at found, .inl rfl⟩
    · simp only [beginState, registry, control, edit, setAt, if_neg eq] at atQ
      exact .base ⟨q, fib, atQ, hq⟩
  | iter a draw =>
    obtain ⟨row, found, h, hit, land, continues, rfl⟩ := smove
    exact closedFrom_subset (fun _ hc => seed_of_sourceLanded wi ag found h.1 closed land (fun _ => continues) hc) closed
  | finish a draw =>
    obtain ⟨row, found, h, hit, land, _, rfl⟩ := smove
    exact closedFrom_subset (fun _ hc => seed_of_sourceLanded wi ag found h.1 closed land (fun imp => by cases imp) hc) closed
  | divert a =>
    obtain ⟨_, _, _, rfl⟩ := smove
    exact closedFrom_subset (fun _ hc => .base (seed_of_control_nonreloading (fun _ _ _ h => by cases h) hc)) closed
  | divertLand a draw =>
    obtain ⟨row, found, h, hit, land, rfl⟩ := smove
    exact closedFrom_subset (fun _ hc => seed_of_sourceLanded wi ag found h.1 closed land (fun imp => by cases imp) hc) closed
  | leave a =>
    obtain ⟨_, _, _, rfl⟩ := smove
    exact closedFrom_subset (fun _ hc => .base (seed_of_control_nonreloading (fun _ _ _ h => by cases h) hc)) closed
  | unload a =>
    obtain ⟨_, _, _, rfl⟩ := smove
    rw [reflected_rewind]
    exact closedFrom_subset (fun _ hc => .base (seed_of_rewind (seed_of_control_nonreloading (fun _ _ _ h => by cases h) hc))) closed

/-- A single-branch dynamic host execution interleaving monotonic stage compilation
(`compile`), reachability-based stage reclamation (`gc`), and verified kernel steps
(`kernel`), all consistent with one branch-specific fixed total union program `union`.
Compilation and GC consume zero kernel ticks. -/
inductive BranchRun (union : Program V) :
    Nat → LiveProgram Id Id V Id Unit → State V → Prop
  | start :
      BranchRun union 0 (fun _ => none) initialState
  | compile {clock lp lp' s} :
      BranchRun union clock lp s →
      Extends lp lp' →
      AgreesWith lp' union →
      BranchRun union clock lp' s
  | gc {clock lp s} (keep : Id → Prop) [DecidablePred keep] :
      BranchRun union clock lp s →
      (∀ c, Reachable lp (Seed (registry s.rows)) c → keep c) →
      BranchRun union clock (prune lp keep) s
  | kernel {clock lp s t cmd} :
      BranchRun union clock lp s →
      (∀ a d, cmd = .insert a d → ClosedFrom lp (fun c => c = d.entry)) →
      LiveMove lp s (clock + 1) cmd t →
      BranchRun union (clock + 1) lp t

/-- Every reachable state of a single-branch dynamic host run agrees with the branch's
fixed union program, stays closed on all reachable stage labels, and corresponds
step-for-step to a `CordisClojure.Run` over the fixed union program. -/
theorem branchRun_sound {union : Program V} {clock lp s} (run : BranchRun union clock lp s) :
    AgreesWith lp union ∧ ClosedFrom lp (Seed (registry s.rows)) ∧ Run union clock s := by
  induction run with
  | start =>
    refine ⟨?_, ?_, .start⟩
    · intro _ _ h; cases h
    · intro c hc
      have emptySeed : ∀ x, ¬ Seed (registry (initialState (V := V)).rows) x := by
        rintro x ⟨a, f, atA, _⟩
        simp [registry, initialState] at atA
      have : False := by
        induction hc with
        | base hs => exact emptySeed _ hs
        | edge _ e => obtain ⟨_, h, _⟩ := e; cases h
      exact False.elim this
  | compile _ ext ag' ih =>
    obtain ⟨_, closed, fixed⟩ := ih
    exact ⟨ag', closedFrom_of_extends ext closed, fixed⟩
  | gc keep _ covers ih =>
    obtain ⟨ag, closed, fixed⟩ := ih
    exact ⟨prune_agreesWith ag, prune_preserves_closedFrom covers closed, fixed⟩
  | kernel _ insertClosed move ih =>
    obtain ⟨ag, closed, fixed⟩ := ih
    have wi := (history fixed).1
    exact ⟨ag, liveMove_preserves_closedFrom wi ag closed insertClosed move,
           .step fixed ((liveMove_iff_sourceMove ag closed).mp move)⟩

/-- Every single-branch host execution with dynamic stage compilation and `gc-stages`
induces a guarded paper history over the branch union program with identical final
registry, incarnation births, and saved inverse words. -/
theorem branchRun_history {union : Program V} {clock lp s} (run : BranchRun union clock lp s) :
    ∃ tr : GuardedHistory.Trace union clock, tr.state clock = registry s.rows ∧ tr.notes clock = notes s.rows :=
  (history (branchRun_sound run).2.2).2

/-- Every single-branch host execution with dynamic stage compilation and `gc-stages`
satisfies `Safety.Owned`, `WellFormed.Disjoint`, and `Safety.ParentClosed`. -/
theorem branchRun_invariants {union : Program V} {clock lp s} (run : BranchRun union clock lp s) :
    Safety.Owned (registry s.rows) ∧ WellFormed.Disjoint (registry s.rows) ∧ Safety.ParentClosed (registry s.rows) :=
  invariants (branchRun_sound run).2.2

/-- Extract the executable GC seed labels (`:entry` and reloading `:pc`) from a finite
actor listing covering the current kernel cut (`reachable-labels` in `cordis.registry`). -/
def cutSeeds (actors : List Id) (s : Rows V) : List Id :=
  actors.flatMap fun a =>
    match s a with
    | none => []
    | some row =>
      match row.phase with
      | .reloading pc _ _ => [row.component.entry, pc]
      | _ => [row.component.entry]

/-- Exact equivalence between the semantic kernel `Seed (registry s)` predicate and the
executable `cutSeeds` list whenever `actors` covers the resident fibers of `s`. -/
theorem seed_iff_mem_cutSeeds {actors : List Id} {s : Rows V}
    (coversActors : ∀ a row, s a = some row → a ∈ actors) (c : Id) :
    Seed (registry s) c ↔ c ∈ cutSeeds actors s := by
  constructor
  · rintro ⟨a, fib, atA, hc⟩
    cases hs : s a with
    | none => simp [registry, hs] at atA
    | some row =>
      simp only [registry, hs, Option.map_some, Option.some.injEq] at atA
      subst atA
      unfold cutSeeds
      apply List.mem_flatMap.mpr
      refine ⟨a, coversActors a row hs, ?_⟩
      rw [hs]; dsimp only
      rcases hc with hEntry | ⟨pc, acc, v, hPh, rfl⟩
      · cases hp : row.phase <;> simp [Row.bare] at hEntry <;> simp [hEntry]
      · cases hp : row.phase with
        | reloading pc' acc' v' =>
          simp only [Row.bare, barePhase, hp, Cordis.Calculus.Phase.reloading.injEq] at hPh
          simp [hPh.1]
        | inactive => simp [Row.bare, barePhase, hp] at hPh
        | active _ _ => simp [Row.bare, barePhase, hp] at hPh
        | unloading _ _ => simp [Row.bare, barePhase, hp] at hPh
  · intro hmem
    unfold cutSeeds at hmem
    obtain ⟨a, _, hrow⟩ := List.mem_flatMap.mp hmem
    cases hs : s a with
    | none => rw [hs] at hrow; cases hrow
    | some row =>
      rw [hs] at hrow
      dsimp only at hrow
      refine ⟨a, row.bare, registry_at hs, ?_⟩
      cases hp : row.phase with
      | reloading pc acc v =>
        rw [hp] at hrow
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
        rcases hrow with rfl | rfl
        · exact .inl rfl
        · exact .inr ⟨c, acc.map (·.token), v, by simp [Row.bare, barePhase, hp], rfl⟩
      | inactive =>
        rw [hp] at hrow
        simp only [List.mem_singleton] at hrow
        exact .inl hrow.symm
      | active _ _ =>
        rw [hp] at hrow
        simp only [List.mem_singleton] at hrow
        exact .inl hrow.symm
      | unloading _ _ =>
        rw [hp] at hrow
        simp only [List.mem_singleton] at hrow
        exact .inl hrow.symm

/-- Constructive executable GC step for `BranchRun`: running `gcHostStages` (driven by
executable `reachableLabels` over `toStageNodes entries` and `cutSeeds actors s`) directly
discharges `BranchRun.gc` without any external reachability premise. -/
theorem BranchRun.gc_executable {union : Program V} {clock s}
    {entries : List (Id × HostStage Id Id V Id Unit)} {actors : List Id}
    (run : BranchRun union clock (evalHostProgram entries) s)
    (coversActors : ∀ a row, s.rows a = some row → a ∈ actors) :
    BranchRun union clock (evalHostProgram (gcHostStages entries (cutSeeds actors s.rows))) s := by
  rw [evalHostProgram_gcHostStages]
  exact BranchRun.gc (fun c => c ∈ reachableLabels (toStageNodes entries) (cutSeeds actors s.rows))
    run (fun c hr => (reachable_evalHostProgram_iff_reachableLabels entries
      (seed_iff_mem_cutSeeds coversActors) c).mp hr)

private theorem find?_append_of_some {α : Type} {p : α → Bool} {xs ys : List α} {a : α}
    (h : xs.find? p = some a) : (xs ++ ys).find? p = some a := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hx : p x
    · simp only [hx] at h ⊢; exact ih h
    · simp only [hx] at h ⊢; exact h

/-- Constructive fresh-stage compilation step for `BranchRun`: appending newly allocated
stages agreeing with `union` directly discharges `BranchRun.compile`. -/
theorem BranchRun.compile_fresh {union : Program V} {clock s}
    {entries added : List (Id × HostStage Id Id V Id Unit)}
    (run : BranchRun union clock (evalHostProgram entries) s)
    (addedAgrees : ∀ p ∈ added, union p.1 = p.2.toInstruction) :
    BranchRun union clock (evalHostProgram (entries ++ added)) s := by
  have agOld : AgreesWith (evalHostProgram entries) union := (branchRun_sound run).1
  refine BranchRun.compile run (evalHostProgram_append_extends entries added) ?_
  intro c instr hlp
  unfold evalHostProgram at hlp
  cases hf : (entries ++ added).find? (fun p => p.1 == c) with
  | none => simp [hf] at hlp
  | some p =>
    rw [hf] at hlp
    have hinstr : p.2.toInstruction = instr := Option.some.inj hlp
    have hpc : p.1 = c := beq_iff_eq.mp (List.find?_some (p := fun q : Id × HostStage Id Id V Id Unit => q.1 == c) hf)
    have hmem : p ∈ entries ++ added := List.mem_of_find?_eq_some hf
    cases hfOld : entries.find? (fun q => q.1 == c) with
    | some q =>
      have hsame := find?_append_of_some (ys := added) hfOld
      rw [hsame] at hf
      have hqp : q = p := Option.some.inj hf
      subst hqp
      exact agOld c instr (by unfold evalHostProgram; rw [hfOld]; exact hlp)
    | none =>
      rcases List.mem_append.mp hmem with hInE | hInA
      · have hnone := List.find?_eq_none.mp hfOld p hInE
        simp [hpc] at hnone
      · subst hpc; subst hinstr
        exact addedAgrees p hInA

/-- Default padding instruction for never-allocated stage labels when extending a finite
branch allocation log into a total `Program V`. -/
def defaultInstruction : Cordis.Stages.Instruction Id Id V Id Unit :=
  { action := .unit, next := fun _ => none }

/-- Construct the branch's fixed total union program canonically from its finite
allocation history (no caller-supplied union needed). -/
def unionOfHistory (hist : List (Id × HostStage Id Id V Id Unit)) : Program V :=
  fun c => (evalHostProgram hist c).getD defaultInstruction

/-- Single-branch host execution with non-reused monotonic stage allocation and
executable `gcHostStages`. Every `compile` appends freshly allocated labels disjoint from
all previously allocated labels in `hist` (matching `cordis.registry/fresh-label` via
monotonic `:seq`); `gc` prunes only `live`, never reusing or mutating `hist`. -/
inductive AllocRun (V : Type) :
    List (Id × HostStage Id Id V Id Unit) →
    List (Id × HostStage Id Id V Id Unit) →
    Nat → State V → Prop
  | start : AllocRun V [] [] 0 initialState
  | compile {hist live clock s} (added : List (Id × HostStage Id Id V Id Unit)) :
      AllocRun V hist live clock s →
      (∀ p ∈ added, ∀ q ∈ hist, p.1 ≠ q.1) →
      added.Pairwise (fun p q => p.1 ≠ q.1) →
      AllocRun V (hist ++ added) (live ++ added) clock s
  | gc {hist live clock s} (actors : List Id) :
      AllocRun V hist live clock s →
      (∀ a row, s.rows a = some row → a ∈ actors) →
      AllocRun V hist (gcHostStages live (cutSeeds actors s.rows)) clock s
  | kernel {hist live clock s t cmd} :
      AllocRun V hist live clock s →
      (∀ a d, cmd = .insert a d → ClosedFrom (evalHostProgram live) (fun c => c = d.entry)) →
      LiveMove (evalHostProgram live) s (clock + 1) cmd t →
      AllocRun V hist live (clock + 1) t

private theorem allocRun_hist_nodup {hist live clock s} (run : AllocRun V hist live clock s) :
    hist.Pairwise (fun p q => p.1 ≠ q.1) := by
  induction run with
  | start => exact .nil
  | compile added _ hfresh hnd ih =>
    rw [List.pairwise_append]
    exact ⟨ih, hnd, fun q hq p hp => (hfresh p hp q hq).symm⟩
  | gc _ _ _ ih => exact ih
  | kernel _ _ _ ih => exact ih

private theorem find?_of_mem_pairwise_ne {α β : Type} [DecidableEq α]
    {xs : List (α × β)} (hnd : xs.Pairwise (fun p q => p.1 ≠ q.1))
    {p : α × β} (hp : p ∈ xs) :
    xs.find? (fun q => q.1 == p.1) = some p := by
  induction xs with
  | nil => cases hp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp
    · have hne : x.1 ≠ p.1 := hnd.1 p hmem
      have hbf : (x.1 == p.1) = false := beq_false_of_ne hne
      simp only [hbf]
      exact ih hnd.2 hmem

private theorem allocRun_to_branchRun_ext {hist live clock s}
    (run : AllocRun V hist live clock s) :
    ∀ suffix, (hist ++ suffix).Pairwise (fun p q => p.1 ≠ q.1) →
      BranchRun (unionOfHistory (hist ++ suffix)) clock (evalHostProgram live) s := by
  induction run with
  | start =>
    intro _ _
    exact BranchRun.start
  | @compile hist' live' clock' s' added _ _ _ ih =>
    intro suffix hnd
    have hnd' : (hist' ++ (added ++ suffix)).Pairwise (fun p q => p.1 ≠ q.1) := by
      simpa [List.append_assoc] using hnd
    have hprev : BranchRun (unionOfHistory ((hist' ++ added) ++ suffix)) clock' (evalHostProgram live') s' := by
      simpa [List.append_assoc] using ih (added ++ suffix) hnd'
    apply BranchRun.compile_fresh hprev
    intro p hp
    have hmem : p ∈ (hist' ++ added) ++ suffix :=
      List.mem_append_left _ (List.mem_append_right _ hp)
    have hfind := find?_of_mem_pairwise_ne hnd hmem
    unfold unionOfHistory evalHostProgram
    rw [hfind]
    rfl
  | gc actors _ hcovers ih =>
    intro suffix hnd
    exact BranchRun.gc_executable (ih suffix hnd) hcovers
  | kernel _ hclosed hmove ih =>
    intro suffix hnd
    exact BranchRun.kernel (ih suffix hnd) hclosed hmove

/-- Every finite single-branch host execution with non-reused stage allocation and
executable `gcHostStages` automatically satisfies `BranchRun` over the canonically
constructed `unionOfHistory hist` (no caller-supplied union or agreement premise). -/
theorem allocRun_to_branchRun {hist live clock s} (run : AllocRun V hist live clock s) :
    BranchRun (unionOfHistory hist) clock (evalHostProgram live) s := by
  have hnd : (hist ++ ([] : List (Id × HostStage Id Id V Id Unit))).Pairwise (fun p q => p.1 ≠ q.1) := by
    simpa using allocRun_hist_nodup run
  simpa using allocRun_to_branchRun_ext run [] hnd

/-- Every single-branch host execution with non-reused stage allocation and executable
`gcHostStages` induces a guarded paper history over `unionOfHistory hist`. -/
theorem allocRun_history {hist live clock s} (run : AllocRun V hist live clock s) :
    ∃ tr : GuardedHistory.Trace (unionOfHistory hist) clock,
      tr.state clock = registry s.rows ∧ tr.notes clock = notes s.rows :=
  branchRun_history (allocRun_to_branchRun run)

/-- Every single-branch host execution with non-reused stage allocation and executable
`gcHostStages` preserves `Safety.Owned`, `WellFormed.Disjoint`, and `Safety.ParentClosed`. -/
theorem allocRun_invariants {hist live clock s} (run : AllocRun V hist live clock s) :
    Safety.Owned (registry s.rows) ∧ WellFormed.Disjoint (registry s.rows) ∧ Safety.ParentClosed (registry s.rows) :=
  branchRun_invariants (allocRun_to_branchRun run)

end CordisClojure

run_cmd Cordis.AxiomAudit.check `CordisClojure #[`Storage, `Captures, `Landing, `Source, `Bridge, `Soundness, `Exactness, `ProgramGC]
