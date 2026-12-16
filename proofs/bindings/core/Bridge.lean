import Source

namespace CordisClojure
open Cordis Cordis.Repairs
variable {V : Type}

theorem reflected_insertable {s : State V} (wi : WellIndexed s) (a d) :
    sourceInsertable s a d ↔ insertable s.rows a d := by
  unfold sourceInsertable insertable
  constructor
  · rintro ⟨(_ : CheckedId a), (_ : CheckedDecl d), free, disjoint⟩
    refine ⟨Classical.not_not.mp free, fun b r present k one two => ?_⟩
    exact disjoint k one ((wi.provided_iff k).mpr ⟨b, r, present, two⟩)
  · rintro ⟨free, disjoint⟩
    refine ⟨CheckedId.intro a, CheckedDecl.intro d, Classical.not_not.mpr free, fun k one hprov => ?_⟩
    obtain ⟨b, r, present, two⟩ := (wi.provided_iff k).mp hprov
    exact disjoint b r present k one two

@[simp] theorem reflected_target (s : Rows V) (row v) : sourceTarget s row v ↔ target s row v := by
  simp [sourceTarget, sourceRouteTarget, target]

/-- A finite routing map gives a Cordis view on the declared requirements.
    Every accepted map supplies all those routes. Its entries elsewhere are immaterial. -/
theorem route_target_iff (s : Rows V) (row : Row V) (routes : Id → Option Id) (v : View)
    (agrees : ∀ k b, row.component.requires k → routes k = some b → v k = b) :
    sourceRouteTarget s row routes ↔
      (∀ k, row.component.requires k → routes k = some (v k)) ∧ target s row v := by
  constructor
  · rintro ⟨live, check⟩
    have covered (k) (req : row.component.requires k) : routes k = some (v k) := by
      obtain ⟨provider, atProvider, _⟩ := check k req
      cases route : routes k with
      | none => simp [route] at atProvider
      | some b => rw [agrees k b req route]
    refine ⟨covered, (reflected_target ..).mp ⟨live, ?_⟩⟩
    intro k req
    simpa [covered k req] using check k req
  · rintro ⟨covered, valid⟩
    obtain ⟨live, check⟩ := (reflected_target ..).mpr valid
    refine ⟨live, ?_⟩
    intro k req
    simpa [covered k req] using check k req

theorem reflected_relied {s : State V} (wi : WellIndexed s) (a) :
    sourceRelied s a ↔ relied s.rows a := by
  unfold sourceRelied relied
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨ne, r, v, k, found, comm, req, route⟩ := (wi.reliedBy_iff a c).mp hc
    exact ⟨c, r, v, k, ne, found, comm, req, route⟩
  · rintro ⟨c, r, v, k, ne, found, comm, req, route⟩
    exact ⟨c, (wi.reliedBy_iff a c).mpr ⟨ne, r, v, k, found, comm, req, route⟩⟩

theorem reflected_removable {s : State V} (wi : WellIndexed s) (a row) :
    sourceRemovable s a row ↔ removable s.rows a row := by
  unfold sourceRemovable removable
  constructor
  · rintro ⟨retired, inactive, empty, noChild⟩
    refine ⟨retired, inactive, empty, fun b p hb hp => noChild ⟨b, (wi.children_iff a b).mpr ⟨p, hb, hp⟩⟩⟩
  · rintro ⟨retired, inactive, empty, noChild⟩
    refine ⟨retired, inactive, empty, fun ⟨b, hb⟩ => ?_⟩
    obtain ⟨p, found, hp⟩ := (wi.children_iff a b).mp hb
    exact noChild b p found hp

private theorem edit_missing {s : Rows V} {a} (absent : s a = none) (f) : edit s a f = s := by
  funext q; by_cases eq : q = a <;> simp [edit, setAt, eq, absent]

private theorem undo_missing_key {s : Rows V} {a k r} (found : s a = some r) (absent : r.table k = none) (inv : V → V) :
    operateUndo s a k inv = s := by
  have tab : setAt r.table k ((r.table k).map inv) = r.table := by
    funext q; by_cases eq : q = k <;> simp [setAt, eq, absent]
  funext q
  by_cases eq : q = a
  · subst q; simp only [operateUndo, edit, setAt, ite_true, found, Option.map_some]
    congr 2
  · simp [operateUndo, edit, setAt, eq]

/-- The source 'find' distinguishes an absent binding from a stored nil/false
    value. The only conditional retirement uses the stamped birth. -/
theorem reflected_recover (s : Rows V) (capture : Capture V) : sourceRecover s capture = recover s capture := by
  obtain ⟨token, n⟩ := capture
  cases token with
  | unit => rfl
  | retire => rfl
  | restrict a k =>
    cases h : s a with
    | none => simpa [sourceRecover, recover, h, write] using (edit_missing h _).symm
    | some r => simp [sourceRecover, recover, h]
  | operate a k inv =>
    cases h : s a with
    | none => simpa [sourceRecover, recover, h, operateUndo] using (edit_missing h _).symm
    | some r =>
      cases binding : r.table k with
      | none => simpa [sourceRecover, recover, h, binding] using (undo_missing_key h binding inv).symm
      | some x =>
        funext q; by_cases eq : q = a <;> simp [sourceRecover, recover, eq, h, binding, edit, write, operateUndo, setAt]

@[simp] theorem reflected_rewind (s : Rows V) (word : List (Capture V)) : sourceRewind s word = rewind s word := by
  have functions : sourceRecover (V := V) = recover := funext fun s => funext (reflected_recover s)
  simp only [sourceRewind, rewind, functions]

end CordisClojure
