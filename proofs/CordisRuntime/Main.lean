import CordisRuntime.Endpoint
import Cordis.AxiomAudit
import Lean.Elab.Deriving.FromToJson

/-! Line-oriented JSON transport. One subprocess owns one empty-origin
session. Requests contain the proposed after-cut, never the previous cut. -/

open Lean

namespace CordisRuntime

deriving instance FromJson for Value, Code, Declaration, Token, Saved, Status, Row, Request
deriving instance FromJson for Cordis.Labeled.Rule
deriving instance FromJson for Proposal

inductive Message where
  | protocol (version : Nat)
  | check (cut : Nat) (proposal : Proposal)
  | quiet (cut : Nat)
  | pruned (cut : Nat)
  | support (cut : Nat)
  | compareRootJournals (left right : List Proposal)
  | compareJournals (left right : List Proposal)
  | restore (journal : List Proposal)
  deriving FromJson

structure Session where
  rows : Rows := []
  cut : Nat := 0

def reply (session : Session) (message : Message) : Except String Session :=
  match message with
  | .protocol version =>
    if version = 2 then .ok session else .error "unsupported Cordis checker protocol"
  | .check cut proposal =>
    if cut = session.cut + 1 ∧ (check session.rows cut proposal).isSome then
      .ok ⟨proposal.after, cut⟩
    else .error "rejected transition or cut index"
  | .quiet cut =>
    if cut = session.cut ∧ quiet session.rows then .ok session
    else .error "registry is not quiescent at the supplied cut"
  | .pruned cut =>
    if cut = session.cut ∧ quiet session.rows ∧ vestigeNormal session.rows then .ok session
    else .error "registry is not quiescent and fully pruned at the supplied cut"
  | .support cut =>
    if cut = session.cut ∧ supportReady session.rows then .ok session
    else .error "support premises failed at the supplied cut"
  | .compareRootJournals left right =>
    if checkRootOnlyConfluence left right then .ok session
    else .error "root-only confluence premises failed"
  | .compareJournals left right =>
    if checkConfluence left right then .ok session
    else .error "journals did not satisfy the executable confluence premises"
  | .restore journal =>
    if session.cut = 0 ∧ validate [] 0 journal then
      .ok ⟨lastRows [] journal, journal.length⟩
    else .error "rejected journal or session already started"

private theorem append_checked (initial : Rows) (cut : Nat) (journal : List Proposal)
    (proposal : Proposal) (accepted : validate initial cut journal = true)
    (next : (check (lastRows initial journal) (cut + journal.length + 1) proposal).isSome = true) :
    validate initial cut (journal ++ [proposal]) = true ∧
      lastRows initial (journal ++ [proposal]) = proposal.after := by
  induction journal generalizing initial cut with
  | nil => exact ⟨by simpa [validate, lastRows] using next, rfl⟩
  | cons first rest ih =>
    obtain ⟨firstAccepted, tailAccepted⟩ := by simpa only [validate, Bool.and_eq_true] using accepted
    have shifted : (check (lastRows first.after rest) (cut + 1 + rest.length + 1) proposal).isSome = true := by
      simpa [lastRows, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using next
    obtain ⟨tail, final⟩ := ih first.after (cut + 1) tailAccepted shifted
    exact ⟨by simpa only [List.cons_append, validate, Bool.and_eq_true] using And.intro firstAccepted tail, final⟩

/-- Every successful protocol step retains an accepted journal with
exactly the rows and cut held by the subprocess. -/
theorem reply_preserves_journal {session next : Session} {message : Message}
    (represented : ∃ journal, validate [] 0 journal = true ∧
      session.rows = lastRows [] journal ∧ session.cut = journal.length)
    (success : reply session message = .ok next) :
    ∃ journal, validate [] 0 journal = true ∧
      next.rows = lastRows [] journal ∧ next.cut = journal.length := by
  obtain ⟨journal, accepted, rows, index⟩ := represented
  cases message with
  | check cut proposal =>
    by_cases allowed : cut = session.cut + 1 ∧ (check session.rows cut proposal).isSome = true
    · have cutAt := allowed.1
      have valid := allowed.2
      have appended := append_checked [] 0 journal proposal accepted (by simpa [← rows, ← index, ← cutAt] using valid)
      have nextEq : next = ⟨proposal.after, cut⟩ := (Except.ok.inj (by simpa only [reply, if_pos allowed] using success)).symm
      subst next
      refine ⟨journal ++ [proposal], appended.1, appended.2.symm, ?_⟩
      simp [cutAt, index]
    · simp [reply, allowed] at success
  | protocol _ | quiet _ | pruned _ | support _ | compareRootJournals _ _ | compareJournals _ _ =>
    simp only [reply] at success
    split at success
    · cases success
      exact ⟨journal, accepted, rows, index⟩
    · contradiction
  | restore fresh =>
    by_cases allowed : session.cut = 0 ∧ validate [] 0 fresh = true
    · have nextEq : next = ⟨lastRows [] fresh, fresh.length⟩ :=
        (Except.ok.inj (by simpa only [reply, if_pos allowed] using success)).symm
      subst next
      exact ⟨fresh, allowed.2, rfl, rfl⟩
    · simp [reply, allowed] at success

theorem support_reply_sound {session next : Session} {cut : Nat}
    (represented : ∃ journal, validate [] 0 journal = true ∧
      session.rows = lastRows [] journal ∧ session.cut = journal.length)
    (success : reply session (.support cut) = .ok next) :
    WellFounded (Cordis.Results.SupportConsults (registry session.rows)) ∧
      Cordis.SupportAtQuiescence.Solution (registry session.rows)
        (Cordis.SupportAtQuiescence.Active (registry session.rows)) ∧
      ∀ set, Cordis.SupportAtQuiescence.Solution (registry session.rows) set →
        set = Cordis.SupportAtQuiescence.Active (registry session.rows) := by
  have checked : supportReady session.rows = true := by
    by_cases allowed : cut = session.cut ∧ supportReady session.rows = true
    · exact allowed.2
    · simp [reply, allowed] at success
  obtain ⟨journal, accepted, rows, _⟩ := represented
  rw [rows] at checked ⊢
  exact certified_support_check journal accepted checked

/-- A successful comparison certifies agreement of the supplied
journals and leaves the live checker session untouched. -/
theorem compare_root_journals_reply_sound {session next : Session} {left right : List Proposal}
    (success : reply session (.compareRootJournals left right) = .ok next) :
    next = session ∧ Cordis.Repairs.GuardedConfluence.EndpointAgreement literalEquality
      (registry (lastRows [] left)) (registry (lastRows [] right)) := by
  by_cases checked : checkRootOnlyConfluence left right = true
  · exact ⟨(Except.ok.inj (by simpa only [reply, if_pos checked] using success)).symm,
      checkRootOnlyConfluence_sound left right checked⟩
  · simp [reply, checked] at success

theorem pruned_reply_sound {session next : Session} {cut : Nat}
    (success : reply session (.pruned cut) = .ok next) :
    cut = session.cut ∧ Cordis.Progress.Quiet (registry session.rows) ∧
      Cordis.Repairs.GuardedHistory.VestigeNormal (registry session.rows) := by
  simp only [reply] at success
  split at success
  · rename_i accepted
    exact ⟨accepted.1, quiet_sound _ accepted.2.1, (vestigeNormal_iff _).mp accepted.2.2⟩
  · contradiction

theorem compare_journals_reply_sound {session next : Session} {left right : List Proposal}
    (success : reply session (.compareJournals left right) = .ok next) :
    next = session ∧ Cordis.Repairs.GuardedConfluence.EndpointAgreement literalEquality
      (registry (lastRows [] left)) (registry (lastRows [] right)) := by
  simp only [reply] at success
  split at success
  · rename_i checked
    exact ⟨(Except.ok.inj success).symm, checkConfluence_sound left right checked⟩
  · contradiction

def serve : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut session : Session := {}
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let response := do
      let message ← Json.parse line >>= fromJson?
      reply session message
    match response with
    | .error message => stdout.putStrLn (Json.mkObj [("error", toJson message)]).compress
    | .ok next =>
      session := next
      stdout.putStrLn (Json.mkObj [("cut", toJson next.cut)]).compress
    stdout.flush

end CordisRuntime

def main : IO Unit := CordisRuntime.serve

run_cmd Cordis.AxiomAudit.check `CordisRuntime
