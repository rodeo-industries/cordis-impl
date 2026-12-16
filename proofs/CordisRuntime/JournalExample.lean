import CordisRuntime.Endpoint

/-! Checked journals with different child draws and the same addressed input. -/
namespace CordisRuntime.JournalExample

private def childDeclaration : Declaration := ⟨[], [], .done⟩

private def spawn : Code := .instantiate [] [] .done .done

private def rootDeclaration : Declaration := ⟨[], ["answer"], .provide "answer" (.integer 42) spawn⟩

private def root : Row := Row.fresh rootDeclaration none 1

private def loading : Row :=
  { root with status := .reloading rootDeclaration.entry [] [] }

private def provision : Saved := ⟨.restrict "root" "answer", 3⟩

private def provisioned : Row :=
  { root with table := [("answer", .integer 42)], status := .reloading spawn [provision] [] }

private def active (draw : Id) : Row :=
  { provisioned with status := .active [⟨.retire draw, 4⟩, provision] [] }

private def child : Row := Row.fresh childDeclaration (some "root") 4

def journal (draw : Id) : List Proposal :=
  [⟨.insert "root" rootDeclaration, .insert, [("root", root)]⟩,
   ⟨.begin "root" [], .begin, [("root", loading)]⟩,
   ⟨.advance "root" none false, .iter, [("root", provisioned)]⟩,
   ⟨.advance "root" (some draw) false, .finish, [("root", active draw), (draw, child)]⟩,
   ⟨.retire draw 4, .retire, [(draw, {child with retired := true}), ("root", active draw)]⟩]

private theorem left_accepted : validate [] 0 (journal "left-child") = true := by decide
private theorem right_accepted : validate [] 0 (journal "right-child") = true := by decide

private theorem journal_first_commands (left : Bool) (tail : List Proposal) :
    let full := journal (if left then "left-child" else "right-child") ++ tail
    journalAddress full 4 = some (.child (.root 0) 1) ∧
    ([0, 1, 2, 3, 4] : List Nat).filterMap (journalCommandAt full) =
      [.insert "root" rootDeclaration, .retire (.child (.root 0) 1) childDeclaration] := by
  let draw := if left then "left-child" else "right-child"
  have birth : journalAddress (journal draw ++ tail) 4 = some (.child (.root 0) 1) := by
    rw [journalAddress]
    have allocation : journalEventAt (journal draw ++ tail) 3 = some (.lifecycle .finish "root") := by cases left <;> rfl
    rw [allocation]
    have rootBirth : journalAddress (journal draw ++ tail) 1 = some (.root 0) := by
      rw [journalAddress]
      cases left <;> rfl
    have liveRoot : live (lastRows [] ((journal draw ++ tail).take 3)) "root" = some 1 := by cases left <;> rfl
    simp only [Option.bind_eq_bind, Option.bind_some, Cordis.Repairs.Vestigial.eventActor, liveRoot,
      show 1 < 3 + 1 by decide, if_true, rootBirth, Option.map_some]
    cases left <;> rfl
  have retireEvent : journalEventAt (journal draw ++ tail) 4 = some (.command (.retire draw)) := by cases left <;> rfl
  have retireCommand : journalCommandAt (journal draw ++ tail) 4 = some (.retire (.child (.root 0) 1) childDeclaration) := by
    rw [journalCommandAt, retireEvent]
    have found : (lastRows [] ((journal draw ++ tail).take 4)).get draw = some child := by
      cases left <;> rfl
    simp only [Option.bind_eq_bind, Option.bind_some, found, child, Row.fresh, birth]
    rfl
  have insertCommand : journalCommandAt (journal draw ++ tail) 0 = some (.insert "root" rootDeclaration) := by cases left <;> rfl
  have beginEvent : journalCommandAt (journal draw ++ tail) 1 = none := by cases left <;> rfl
  have iterEvent : journalCommandAt (journal draw ++ tail) 2 = none := by cases left <;> rfl
  have finishEvent : journalCommandAt (journal draw ++ tail) 3 = none := by cases left <;> rfl
  refine ⟨birth, ?_⟩
  change ([0, 1, 2, 3, 4] : List Nat).filterMap (journalCommandAt (journal draw ++ tail)) = _
  simp [insertCommand, beginEvent, iterEvent, finishEvent, retireCommand]

private theorem journal_commands (left : Bool) :
    journalCommands (journal (if left then "left-child" else "right-child")) =
      [.insert "root" rootDeclaration, .retire (.child (.root 0) 1) childDeclaration] := by
  have commands := (journal_first_commands left []).2
  cases left <;> exact commands

theorem different_draws_same_addressed_input :
    sameJournalInput (journal "left-child") (journal "right-child") = true := by
  apply (sameJournalInput_iff _ _).mpr
  unfold journalInput
  exact congrArg (List.map JournalCommand.spec) ((journal_commands true).trans (journal_commands false).symm)

theorem checked_draws_have_equal_bindings :
    ∃ names : Cordis.Renaming.Permutation Id, ∀ owner key,
      binding (lastRows [] (journal "left-child")) owner key =
        binding (lastRows [] (journal "right-child")) (names.toFun owner) key :=
  certified_confluence_without_unloads _ _ left_accepted right_accepted
    (by decide) (by decide) (by decide) (by decide) different_draws_same_addressed_input

theorem observed_provision :
    binding (lastRows [] (journal "left-child")) "root" "answer" = some (.integer 42) := by decide

/-- This accepted support calculation includes the published answer. -/
theorem provisioned_journal_support :
    let state := registry (lastRows [] (journal "left-child"))
    WellFounded (Cordis.Results.SupportConsults state) ∧
      Cordis.SupportAtQuiescence.Solution state (Cordis.SupportAtQuiescence.Active state) ∧
      ∀ set, Cordis.SupportAtQuiescence.Solution state set →
        set = Cordis.SupportAtQuiescence.Active state :=
  certified_support_check _ left_accepted (by decide)

theorem pruning_keeps_the_root :
    pruneVestiges (lastRows [] (journal "left-child")) = [("root", active "left-child")] := by decide

/-- The first inverse retires the child. The next inverse clears the
root's provision. Both prefixes are evaluated by the strict runtime. -/
theorem rollback_prefix_bindings :
    let rows := lastRows [] (journal "left-child")
    ((discharge (live rows) rows ((savedAt rows "root").take 1)).bind
      (fun result => binding result "root" "answer")) = some (.integer 42) ∧
    ((discharge (live rows) rows ((savedAt rows "root").take 2)).bind
      (fun result => binding result "root" "answer")) = none := by
  decide

private def leftCleaned : List Proposal :=
  journal "left-child" ++ [⟨.remove "left-child" 4, .remove, [("root", active "left-child")]⟩]

/-- One journal removes a retired child and the other retains it. The
prefixes also use different draws for the child. -/
theorem different_cleanup_same_endpoint :
    sameJournalInput leftCleaned (journal "right-child") = false ∧
      ∃ names : Cordis.Renaming.Permutation Id, ∀ owner key,
        binding (lastRows [] leftCleaned) owner key =
          binding (lastRows [] (journal "right-child")) (names.toFun owner) key := by
  let cleanup : List Proposal := [⟨.remove "left-child" 4, .remove, [("root", active "left-child")]⟩]
  have suffixAccepted : checkVestigeSuffix (lastRows [] (journal "left-child")) 5 cleanup = true := by decide
  refine ⟨?_, endpoint_bindings ?_⟩
  · have removeCommand : journalCommandAt leftCleaned 5 =
        some (.remove (.child (.root 0) 1) childDeclaration) := by
      rw [journalCommandAt, show journalEventAt leftCleaned 5 = some (.command (.remove "left-child")) from rfl]
      have found : (lastRows [] (leftCleaned.take 5)).get "left-child" = some {child with retired := true} := rfl
      have address : journalAddress leftCleaned 4 = some (.child (.root 0) 1) := (journal_first_commands true cleanup).1
      simp only [Option.bind_eq_bind, Option.bind_some, found, child, Row.fresh, address]
      rfl
    have splitCommands : journalCommands leftCleaned =
        [.insert "root" rootDeclaration, .retire (.child (.root 0) 1) childDeclaration,
          .remove (.child (.root 0) 1) childDeclaration] := by
      change (([0, 1, 2, 3, 4] ++ [5] : List Nat).filterMap (journalCommandAt leftCleaned)) = _
      rw [List.filterMap_append, show ([0, 1, 2, 3, 4] : List Nat).filterMap (journalCommandAt leftCleaned) =
        _ from (journal_first_commands true cleanup).2]
      simp [removeCommand]
    cases equal : sameJournalInput leftCleaned (journal "right-child") with
    | false => rfl
    | true =>
      have commands := (sameJournalInput_iff _ _).mp equal
      unfold journalInput at commands
      have rightCommands : journalCommands (journal "right-child") =
          [.insert "root" rootDeclaration, .retire (.child (.root 0) 1) childDeclaration] := journal_commands false
      rw [splitCommands, rightCommands] at commands
      cases commands
  · apply sameJournalInputUpToVestigeSuffix_sound
    exact sameJournalInputUpToVestigeSuffix_complete (journal "left-child") (journal "right-child") cleanup []
      left_accepted right_accepted (by decide) (by decide) (by decide) (by decide)
      suffixAccepted rfl different_draws_same_addressed_input

private def replacement : Row := Row.fresh childDeclaration none 7

def reused : List Proposal :=
  journal "left-child" ++
    [⟨.remove "left-child" 4, .remove, [("root", active "left-child")]⟩,
     ⟨.insert "left-child" childDeclaration, .insert,
       [("left-child", replacement), ("root", active "left-child")]⟩]

theorem reuse_accepted : validate [] 0 reused = true := by decide

theorem stale_external_retirement_rejected :
    execute (lastRows [] reused) 8 (.retire "left-child" 4) = none := rfl

theorem stale_saved_retirement_skips_replacement :
    let rows := lastRows [] reused
    discharge (live rows) rows ((savedAt rows "root").take 1) = some rows := by decide

private def unloading : Row :=
  { (active "left-child") with retired := true, status := .unloading [⟨.retire "left-child", 4⟩, provision] [] }

private def unloaded : Row := { root with retired := true }

def unloadAfterReuse : List Proposal :=
  reused ++
    [⟨.retire "root" 1, .retire,
        [("root", {active "left-child" with retired := true}), ("left-child", replacement)]⟩,
     ⟨.leave "root", .leave, [("root", unloading), ("left-child", replacement)]⟩,
     ⟨.unload "root", .unload, [("root", unloaded), ("left-child", replacement)]⟩]

theorem unload_after_reuse_accepted : validate [] 0 unloadAfterReuse = true := by decide

theorem unload_preserves_replacement :
    (lastRows [] unloadAfterReuse).get "left-child" = some replacement ∧
      binding (lastRows [] unloadAfterReuse) "root" "answer" = none := by decide

def quietAfterReuse : List Proposal :=
  unloadAfterReuse ++
    [⟨.begin "left-child" [], .begin,
        [("left-child", {replacement with status := .reloading .done [] []}), ("root", unloaded)]⟩,
     ⟨.advance "left-child" none false, .finish,
        [("left-child", {replacement with status := .active [⟨.unit, 12⟩] []}), ("root", unloaded)]⟩]

private theorem quiet_reuse_accepted : validate [] 0 quietAfterReuse = true := by decide

/-- The old retire capture skips the reused name and the active replacement
is the only member of support after the actual unload. -/
theorem support_after_guarded_unload_and_reuse :
    let state := registry (lastRows [] quietAfterReuse)
    Cordis.SupportAtQuiescence.Solution state (· = "left-child") ∧
      ∀ set, Cordis.SupportAtQuiescence.Solution state set → set = (· = "left-child") := by
  obtain ⟨_, fixed, unique⟩ := certified_support_check _ quiet_reuse_accepted (by decide)
  have exactActive : Cordis.SupportAtQuiescence.Active (registry (lastRows [] quietAfterReuse)) =
      (· = "left-child") := by
    funext name
    apply propext
    by_cases isReplacement : name = "left-child"
    · subst name
      exact ⟨fun _ => rfl, fun _ => ⟨_, rfl, trivial⟩⟩
    · by_cases isRoot : name = "root"
      · subst name
        have rootAt : registry (lastRows [] quietAfterReuse) "root" = some (unloaded.spec "root") := rfl
        simp [Cordis.SupportAtQuiescence.Active, rootAt, unloaded, root, Row.fresh,
          Row.spec, Status.spec, Cordis.Calculus.Phase.available]
      · simp [Cordis.SupportAtQuiescence.Active, registry, quietAfterReuse, unloadAfterReuse,
          reused, journal, lastRows, Entries.get, List.lookup,
          beq_false_of_ne isReplacement, beq_false_of_ne isRoot, isReplacement]
  rw [exactActive] at fixed unique
  exact ⟨fixed, unique⟩

theorem reuse_root_word :
    journalRoots quietAfterReuse =
      [.insert "root" rootDeclaration.spec, .insert "left-child" childDeclaration.spec, .retire "root"] := rfl

/-- Excision and canonical alignment preserve the later root insertion,
even though the removed episode originally allocated a child at that name. -/
theorem canonical_reuse_keeps_root_word :
    letI : Setoid Scalar := Cordis.TypedCoeffectReplay.setoid literalEquality
    ∃ (length : Nat) (reduced moved : Cordis.Repairs.GuardedHistory.Trace program length),
      Cordis.Repairs.GuardedCanonicalSchedule.Canonical
        (Cordis.Repairs.GuardedBirthAddresses.orchestrationInput reduced) moved ∧
      Cordis.Repairs.GuardedCompleteAlignment.ScheduleAlignmentPath reduced moved ∧
      Cordis.Repairs.GuardedHistory.originalRoots moved =
        [.insert "root" rootDeclaration.spec, .insert "left-child" childDeclaration.spec, .retire "root"] ∧
      Cordis.Repairs.GuardedConfluence.EndpointAgreement literalEquality
        (registry (lastRows [] quietAfterReuse)) (moved.state length) ∧
      length < quietAfterReuse.length := by
  obtain ⟨trace, length, reduced, moved, _, events, _, _, canonical, path, roots, agreement, shorter⟩ :=
    certified_normalization quietAfterReuse quiet_reuse_accepted (by decide)
  have closed : Nonempty (Cordis.Repairs.GuardedHistory.ClosedEpisode trace) := by
    apply Classical.byContradiction
    intro opened
    have none := (journal_open_iff_no_unloads quietAfterReuse trace events).mp opened
    have unload : noUnloads quietAfterReuse = false := by decide
    rw [unload] at none
    cases none
  exact ⟨length, reduced, moved, canonical, path, roots.trans reuse_root_word, agreement, shorter closed⟩

private def rootReuseJournal (activated : Bool) : List Proposal :=
  let decl : Declaration := ⟨[], ["answer"], .provide "answer" (.integer 42) .done⟩
  let old := Row.fresh decl none 1
  let active := {old with table := [("answer", .integer 42)], status := .active [⟨.restrict "root" "answer", 3⟩] []}
  let retired := {old with retired := true}
  let middle : List Proposal :=
    if activated then
      [⟨.begin "root" [], .begin, [("root", {old with status := .reloading decl.entry [] []})]⟩,
       ⟨.advance "root" none false, .finish, [("root", active)]⟩,
       ⟨.retire "root" 1, .retire, [("root", {active with retired := true})]⟩,
       ⟨.leave "root", .leave, [("root", {active with retired := true, status := .unloading [⟨.restrict "root" "answer", 3⟩] []})]⟩,
       ⟨.unload "root", .unload, [("root", retired)]⟩]
    else [⟨.retire "root" 1, .retire, [("root", retired)]⟩]
  let birth := middle.length + 3
  let next := Row.fresh childDeclaration none birth
  [⟨.insert "root" decl, .insert, [("root", old)]⟩] ++ middle ++
    [⟨.remove "root" 1, .remove, []⟩,
     ⟨.insert "root" childDeclaration, .insert, [("root", next)]⟩,
     ⟨.begin "root" [], .begin, [("root", {next with status := .reloading .done [] []})]⟩,
     ⟨.advance "root" none false, .finish, [("root", {next with status := .active [⟨.unit, birth + 2⟩] []})]⟩]

theorem closed_root_episode_reuse_confluence :
    noUnloads (rootReuseJournal true) = false ∧
      Cordis.Repairs.GuardedConfluence.EndpointAgreement literalEquality
        (registry (lastRows [] (rootReuseJournal true))) (registry (lastRows [] (rootReuseJournal false))) := by
  refine ⟨by decide, ?_⟩
  have rootBirth (activated : Bool) : journalAddress (rootReuseJournal activated) 1 = some (.root 0) := by
    rw [journalAddress]
    cases activated <;> rfl
  have rootOnly (activated : Bool) : rootOnlyJournalInput (rootReuseJournal activated) = true := by
    unfold rootOnlyJournalInput journalCommands
    rw [List.all_filterMap]
    apply List.all_eq_true.mpr
    intro cut inside
    have bounded := List.mem_range.mp inside
    have limit : cut < 10 := by
      cases activated
      · change cut < 6 at bounded
        omega
      · exact bounded
    have casesCut : cut = 0 ∨ cut = 1 ∨ cut = 2 ∨ cut = 3 ∨ cut = 4 ∨ cut = 5 ∨
        cut = 6 ∨ cut = 7 ∨ cut = 8 ∨ cut = 9 := by omega
    rcases casesCut with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases activated <;> try rfl
    all_goals
      unfold journalCommandAt
      first
      | rw [show journalEventAt (rootReuseJournal true) 3 = some (.command (.retire "root")) from rfl]
      | rw [show journalEventAt (rootReuseJournal true) 6 = some (.command (.remove "root")) from rfl]
      | rw [show journalEventAt (rootReuseJournal false) 1 = some (.command (.retire "root")) from rfl]
      | rw [show journalEventAt (rootReuseJournal false) 2 = some (.command (.remove "root")) from rfl]
      simp only [Option.bind_eq_bind, Option.bind_some]
      first
      | rw [show (lastRows [] ((rootReuseJournal true).take 3)).get "root" = some _ from rfl]
      | rw [show (lastRows [] ((rootReuseJournal true).take 6)).get "root" = some _ from rfl]
      | rw [show (lastRows [] ((rootReuseJournal false).take 1)).get "root" = some _ from rfl]
      | rw [show (lastRows [] ((rootReuseJournal false).take 2)).get "root" = some _ from rfl]
      all_goals simp [Row.fresh, rootBirth]
  exact certified_confluence_of_root_only_journals _ _ (by decide) (by decide) (by decide) (by decide)
    (rootOnly true) (rootOnly false) rfl

/-- Each inactive root needs the key declared by the other root. No
binding has been produced, so the journal is quiet but support is cyclic. -/
private def cyclicJournal : List Proposal :=
  let left : Declaration := ⟨["b"], ["a"], .done⟩
  let right : Declaration := ⟨["a"], ["b"], .done⟩
  let a := Row.fresh left none 1
  let b := Row.fresh right none 2
  [⟨.insert "a" left, .insert, [("a", a)]⟩,
   ⟨.insert "b" right, .insert, [("b", b), ("a", a)]⟩]

theorem quiet_cyclic_support_rejected :
    validate [] 0 cyclicJournal = true ∧ quiet (lastRows [] cyclicJournal) = true ∧
      totalProvisions (lastRows [] cyclicJournal) = true ∧
      supportAcyclic (lastRows [] cyclicJournal) = false := by decide

end CordisRuntime.JournalExample

run_cmd Cordis.AxiomAudit.check `CordisRuntime.JournalExample
