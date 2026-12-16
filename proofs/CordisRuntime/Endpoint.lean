import CordisRuntime.Laws

/-! Compute the fully pruned endpoint using the checked removal guard. -/
namespace CordisRuntime

open Cordis
open Cordis.Repairs.GuardedHistory (VestigeErasures VestigeNormal)
open Cordis.Repairs.LegalHistory (rootAt)

private theorem removable_complete {rows : Rows} {name : Id} {row : Row}
    (found : rows.get name = some row) (allowed : Calculus.Removable (registry rows) name) :
    removable rows name row = true := by
  simp only [Calculus.Removable, registry, found, Option.map_some, Row.spec] at allowed
  obtain ⟨retired, inactive, empty, children⟩ := allowed
  have idle : row.status = .inactive := by
    cases status : row.status <;> simp [status, Status.spec] at inactive ⊢
  have table : row.table = [] := by
    cases present : row.table with
    | nil => rfl
    | cons entry remaining =>
      have absent := empty entry.1
      simp [present, Entries.get] at absent
  simp only [removable, Bool.and_eq_true, decide_eq_true_eq, allRows_iff]
  refine ⟨⟨⟨retired, idle⟩, by simp [table]⟩, ?_⟩
  intro child entry present
  simpa [registry, present, Row.spec] using children child

private def vestigeAt (rows : Rows) (name : Id) : Bool :=
  ((rows.get name).map fun row => row.parent.isSome && removable rows name row).getD false

private theorem vestigeAt_iff (rows : Rows) (name : Id) :
    vestigeAt rows name = true ↔ Calculus.Removable (registry rows) name ∧ rootAt (registry rows) name = false := by
  cases found : rows.get name with
  | none => simp [vestigeAt, found, Calculus.Removable, registry]
  | some row =>
    have guard : removable rows name row = true ↔ Calculus.Removable (registry rows) name :=
      ⟨removable_sound rows name row found, removable_complete found⟩
    simp only [vestigeAt, found, Option.map_some, Option.getD_some, Bool.and_eq_true, guard]
    have child : row.parent.isSome = true ↔ rootAt (registry rows) name = false := by
      cases parent : row.parent <;> simp_all [rootAt, registry, Row.spec]
    rw [child, and_comm]

private def pruneWithFuel : Nat → Rows → Rows
  | 0, rows => rows
  | fuel + 1, rows =>
    match rows.find? (fun entry => vestigeAt rows entry.1) with
    | none => rows
    | some entry => pruneWithFuel fuel (rows.set entry.1 none)

def pruneVestiges (rows : Rows) : Rows := pruneWithFuel rows.length rows

private theorem pruneWithFuel_spec (fuel : Nat) (rows : Rows) (bounded : rows.length ≤ fuel) :
    VestigeErasures (registry rows) (registry (pruneWithFuel fuel rows)) ∧
      VestigeNormal (registry (pruneWithFuel fuel rows)) := by
  induction fuel generalizing rows with
  | zero =>
    have empty : rows = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero bounded)
    subst rows
    exact ⟨.refl _, fun _ impossible => False.elim impossible⟩
  | succ fuel ih =>
    cases found : rows.find? (fun entry => vestigeAt rows entry.1) with
    | none =>
      simp only [pruneWithFuel, found]
      refine ⟨.refl _, ?_⟩
      intro name ready child
      have present : (rows.lookup name).isSome = true := by
        have existsRow := Transposition.removable_present (registry rows) name ready
        cases row : rows.get name <;> simp_all [registry, Entries.get]
      obtain ⟨entry, member, same⟩ := List.lookup_isSome_iff.mp present
      exact (List.find?_eq_none.mp found entry member)
        (by simpa [beq_iff_eq.mp same] using (vestigeAt_iff rows name).mpr ⟨ready, child⟩)
    | some entry =>
      have checked : (fun (pair : Id × Row) => vestigeAt rows pair.1) entry = true := List.find?_some (p := fun (pair : Id × Row) => vestigeAt rows pair.1) (a := entry) found
      have eligible := (vestigeAt_iff rows entry.1).mp checked
      have shorter : (rows.set entry.1 none).length < rows.length := by
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨entry, List.mem_of_find?_eq_some found, by simp⟩
      obtain ⟨erased, normal⟩ := ih (rows.set entry.1 none) (by omega)
      simp only [pruneWithFuel, found]
      exact ⟨.remove _ eligible.1 eligible.2 (registry_erase rows entry.1 ▸ erased), normal⟩

/-- The executable result is a legal and fully pruned endpoint. -/
theorem pruneVestiges_spec (rows : Rows) :
    VestigeErasures (registry rows) (registry (pruneVestiges rows)) ∧
      VestigeNormal (registry (pruneVestiges rows)) :=
  pruneWithFuel_spec rows.length rows (Nat.le_refl _)

/-- Check the scheduler's stopping condition directly on the current cut. -/
def vestigeNormal (rows : Rows) : Bool :=
  allRows rows fun name _ => !vestigeAt rows name

theorem vestigeNormal_iff (rows : Rows) :
    vestigeNormal rows = true ↔ VestigeNormal (registry rows) := by
  rw [vestigeNormal, allRows_iff]
  constructor
  · intro finished name removable child
    have found := Transposition.removable_present (registry rows) name removable
    cases row : rows.get name with
    | none => simp [registry, row] at found
    | some r =>
      have present := (vestigeAt_iff rows name).mpr ⟨removable, child⟩
      simpa [present] using finished name r row
  · intro normal name _ _
    cases eligible : vestigeAt rows name with
    | false => rfl
    | true =>
      obtain ⟨removable, child⟩ := (vestigeAt_iff rows name).mp eligible
      exact False.elim (normal name removable child)

/-- The endpoint comparison may use the concrete output of the pruning pass. -/
theorem endpointAgreement_iff_pruneVestiges (left right : Rows) :
    letI : Setoid Scalar := TypedCoeffectReplay.setoid literalEquality
    Repairs.GuardedConfluence.EndpointAgreement literalEquality (registry left) (registry right) ↔
      Repairs.GuardedCutState.ProjectedAgreement
        (registry (pruneVestiges left)) (registry (pruneVestiges right)) :=
  Repairs.GuardedConfluence.endpointAgreement_iff_normal literalEquality
    (pruneVestiges_spec left).1 (pruneVestiges_spec right).1
    (pruneVestiges_spec left).2 (pruneVestiges_spec right).2

/-- Check a suffix of actual removal proposals from a known cut.
Only removable children can be discarded. Every proposal still passes
the ordinary runtime checker, including its birth stamp and output rows. -/
def checkVestigeSuffix (rows : Rows) (cut : Nat) : List Proposal → Bool
  | [] => true
  | proposal :: rest =>
    match check rows (cut + 1) proposal with
    | some (.command (.remove name)) => vestigeAt rows name && checkVestigeSuffix proposal.after (cut + 1) rest
    | _ => false

theorem checked_vestige_suffix (rows : Rows) (cut : Nat) (suffix : List Proposal)
    (checked : checkVestigeSuffix rows cut suffix = true) :
    validate rows cut suffix = true ∧ VestigeErasures (registry rows) (registry (lastRows rows suffix)) := by
  induction suffix generalizing rows cut with
  | nil => exact ⟨rfl, .refl _⟩
  | cons proposal rest ih =>
    cases selected : check rows (cut + 1) proposal with
    | none => simp [checkVestigeSuffix, selected] at checked
    | some event =>
      cases event with
      | lifecycle => simp [checkVestigeSuffix, selected] at checked
      | command command =>
        cases command with
        | insert | retire => simp [checkVestigeSuffix, selected] at checked
        | remove name =>
          obtain ⟨eligible, tail⟩ := by simpa only [checkVestigeSuffix, selected, Bool.and_eq_true] using checked
          obtain ⟨accepted, erased⟩ := ih proposal.after (cut + 1) tail
          have native := (check_sound rows (cut + 1) proposal _ selected).2.1
          have endpoint : registry proposal.after = Calculus.erase (registry rows) name := native.2
          have guards := (vestigeAt_iff rows name).mp eligible
          refine ⟨by simp [validate, selected, accepted], .remove name guards.1 guards.2 ?_⟩
          simpa only [lastRows, ← endpoint] using erased

private theorem lastRows_append (rows : Rows) (initial suffix : List Proposal) :
    lastRows rows (initial ++ suffix) = lastRows (lastRows rows initial) suffix := by
  induction initial generalizing rows with
  | nil => rfl
  | cons proposal rest ih => exact ih proposal.after

/-- Matching quiet, open prefixes imply confluence even if the journals
end with different checked sequences of removable-child cleanup. -/
theorem certified_confluence_with_vestige_suffixes (left right leftSuffix rightSuffix : List Proposal)
    (leftAccepted : validate [] 0 left = true) (rightAccepted : validate [] 0 right = true)
    (leftQuiet : quiet (lastRows [] left) = true) (rightQuiet : quiet (lastRows [] right) = true)
    (leftNoUnload : noUnloads left = true) (rightNoUnload : noUnloads right = true)
    (leftCleanup : checkVestigeSuffix (lastRows [] left) left.length leftSuffix = true)
    (rightCleanup : checkVestigeSuffix (lastRows [] right) right.length rightSuffix = true)
    (same : sameJournalInput left right = true) :
    Repairs.GuardedConfluence.EndpointAgreement literalEquality
      (registry (lastRows [] (left ++ leftSuffix))) (registry (lastRows [] (right ++ rightSuffix))) := by
  letI : Setoid Scalar := TypedCoeffectReplay.setoid literalEquality
  rw [lastRows_append, lastRows_append]
  have unchanged {before after : R} (erased : VestigeErasures before after) :
      Repairs.GuardedConfluence.EndpointAgreement literalEquality before after := by
    obtain ⟨names, compared⟩ := Repairs.GuardedCutState.ProjectedAgreement.refl after
    exact ⟨names, after, after, erased, .refl _, compared⟩
  have leftErased := unchanged (checked_vestige_suffix _ _ _ leftCleanup).2
  have rightErased := unchanged (checked_vestige_suffix _ _ _ rightCleanup).2
  have prefixes := certified_open_endpoint_agreement left right leftAccepted rightAccepted
    leftQuiet rightQuiet leftNoUnload rightNoUnload same
  exact Repairs.GuardedConfluence.EndpointAgreement.trans literalEquality
    (Repairs.GuardedConfluence.EndpointAgreement.symm literalEquality leftErased)
    (Repairs.GuardedConfluence.EndpointAgreement.trans literalEquality prefixes rightErased)

private def quietOpenPrefixes (journal : List Proposal) : List (List Proposal) :=
  (List.range (journal.length + 1)).filterMap fun cut =>
    let head := journal.take cut
    let rows := lastRows [] head
    if validate [] 0 head && quiet rows && noUnloads head &&
        checkVestigeSuffix rows head.length (journal.drop cut) then some head
    else none

/-- Compare original journal inputs after ignoring certified suffix
removals from quiet, open prefixes. Different cleanup lengths are allowed. -/
def sameJournalInputUpToVestigeSuffix (left right : List Proposal) : Bool :=
  let candidates := quietOpenPrefixes right
  (quietOpenPrefixes left).any fun head =>
    candidates.any fun other => sameJournalInput head other

private theorem quietOpenPrefixes_sound {journal head : List Proposal} (listed : head ∈ quietOpenPrefixes journal) :
    ∃ tail, head ++ tail = journal ∧ validate [] 0 head = true ∧ quiet (lastRows [] head) = true ∧
      noUnloads head = true ∧ checkVestigeSuffix (lastRows [] head) head.length tail = true := by
  obtain ⟨cut, _, selected⟩ := List.mem_filterMap.mp listed
  dsimp only at selected
  split at selected
  · rename_i accepted
    obtain ⟨⟨⟨valid, quietCut⟩, opened⟩, cleanup⟩ := by simpa only [Bool.and_eq_true] using accepted
    obtain rfl := Option.some.inj selected
    exact ⟨journal.drop cut, List.take_append_drop cut journal, valid, quietCut, opened, cleanup⟩
  · cases selected

private theorem quietOpenPrefixes_complete (head tail : List Proposal)
    (valid : validate [] 0 head = true) (settled : quiet (lastRows [] head) = true)
    (opened : noUnloads head = true)
    (cleanup : checkVestigeSuffix (lastRows [] head) head.length tail = true) :
    head ∈ quietOpenPrefixes (head ++ tail) := by
  apply List.mem_filterMap.mpr
  refine ⟨head.length, List.mem_range.mpr (by simp only [List.length_append]; omega), ?_⟩
  simp [valid, settled, opened, cleanup]

theorem sameJournalInputUpToVestigeSuffix_complete (left right leftTail rightTail : List Proposal)
    (leftValid : validate [] 0 left = true) (rightValid : validate [] 0 right = true)
    (leftQuiet : quiet (lastRows [] left) = true) (rightQuiet : quiet (lastRows [] right) = true)
    (leftOpen : noUnloads left = true) (rightOpen : noUnloads right = true)
    (leftCleanup : checkVestigeSuffix (lastRows [] left) left.length leftTail = true)
    (rightCleanup : checkVestigeSuffix (lastRows [] right) right.length rightTail = true)
    (same : sameJournalInput left right = true) :
    sameJournalInputUpToVestigeSuffix (left ++ leftTail) (right ++ rightTail) = true :=
  List.any_eq_true.mpr ⟨left, quietOpenPrefixes_complete left leftTail leftValid leftQuiet leftOpen leftCleanup,
    List.any_eq_true.mpr ⟨right, quietOpenPrefixes_complete right rightTail rightValid rightQuiet rightOpen rightCleanup, same⟩⟩

theorem sameJournalInputUpToVestigeSuffix_sound (left right : List Proposal)
    (checked : sameJournalInputUpToVestigeSuffix left right = true) :
    Repairs.GuardedConfluence.EndpointAgreement literalEquality
      (registry (lastRows [] left)) (registry (lastRows [] right)) := by
  obtain ⟨leftHead, leftListed, matched⟩ := List.any_eq_true.mp checked
  obtain ⟨rightHead, rightListed, same⟩ := List.any_eq_true.mp matched
  obtain ⟨leftTail, rfl, leftValid, leftQuiet, leftOpen, leftCleanup⟩ := quietOpenPrefixes_sound leftListed
  obtain ⟨rightTail, rfl, rightValid, rightQuiet, rightOpen, rightCleanup⟩ := quietOpenPrefixes_sound rightListed
  exact certified_confluence_with_vestige_suffixes leftHead rightHead leftTail rightTail
    leftValid rightValid leftQuiet rightQuiet leftOpen rightOpen leftCleanup rightCleanup same

/-- Two decidable, sufficient ways of certifying the repaired endpoint relation. -/
def checkConfluence (left right : List Proposal) : Bool :=
  checkRootOnlyConfluence left right || sameJournalInputUpToVestigeSuffix left right

theorem checkConfluence_sound (left right : List Proposal) (checked : checkConfluence left right = true) :
    Repairs.GuardedConfluence.EndpointAgreement literalEquality
      (registry (lastRows [] left)) (registry (lastRows [] right)) := by
  rcases Bool.or_eq_true_iff.mp checked with roots | addressed
  · exact checkRootOnlyConfluence_sound left right roots
  · exact sameJournalInputUpToVestigeSuffix_sound left right addressed

end CordisRuntime

run_cmd Cordis.AxiomAudit.check `CordisRuntime
