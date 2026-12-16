import CordisHost.Slot
import Cordis.AxiomAudit

/-!
Algebra 1: Disjoint-Ownership Contribution Algebra (`CordisHost.Separation`).

Formalizes finite partial contribution maps as a Separation Algebra / Partial Commutative Monoid
equipped with extensional lookup equivalence (`Equiv`), proves all PCM, congruence, cancellation,
and cross-contribution commutation laws, and proves exact adequacy, deterministic canonical-key
error reporting, rank-permutation invariance, and exact projection to `CordisHost.Slot.applyLayer`
for dedicated `:ownership :disjoint` slots.
-/
namespace CordisHost.Separation

open CordisHost.Slot

/-- Finite partial contribution map with duplicate-free keys. -/
structure ContribMap (K V : Type) where
  entries : List (K × V)
  nodupKeys : (entries.map Prod.fst).Nodup

section CorePCM

variable {K V : Type} [DecidableEq K]

/-- Pointwise lookup on a `ContribMap` (models Clojure `find` / `contains?`, distinguishing
a bound `nil` = `some nil` from an absent key `none`). -/
def lookup (m : ContribMap K V) (k : K) : Option V :=
  (m.entries.find? (fun p => p.1 == k)).map Prod.snd

/-- Extensional lookup equivalence (setoid over `ContribMap`). Iteration order is excluded. -/
def Equiv (m₁ m₂ : ContribMap K V) : Prop :=
  ∀ k : K, lookup m₁ k = lookup m₂ k

infixl:50 " ≈ " => Equiv

theorem equiv_refl (m : ContribMap K V) : m ≈ m := fun _ => rfl
theorem equiv_symm {m₁ m₂ : ContribMap K V} (h : m₁ ≈ m₂) : m₂ ≈ m₁ := fun k => (h k).symm
theorem equiv_trans {m₁ m₂ m₃ : ContribMap K V} (h₁ : m₁ ≈ m₂) (h₂ : m₂ ≈ m₃) : m₁ ≈ m₃ :=
  fun k => (h₁ k).trans (h₂ k)

/-- Empty contribution map (monoid unit). -/
def empty : ContribMap K V := ⟨[], .nil⟩

/-- Domain list of a `ContribMap`. -/
def dom (m : ContribMap K V) : List K := m.entries.map Prod.fst

/-- Separation (disjointness) relation: no key is bound in both maps. -/
def Disjoint (m₁ m₂ : ContribMap K V) : Prop :=
  ∀ k : K, ¬ ((lookup m₁ k).isSome ∧ (lookup m₂ k).isSome)

/-- Decidable disjointness test. -/
def disjointBool (m₁ m₂ : ContribMap K V) : Bool :=
  m₁.entries.all (fun p => (lookup m₂ p.1).isNone)

private theorem lookup_find_some_iff {xs : List (K × V)} (hnd : (xs.map Prod.fst).Nodup)
    {k : K} {v : V} :
    (xs.find? (fun p => p.1 == k)).map Prod.snd = some v ↔ (k, v) ∈ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨k0, v0⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases eq : k0 = k
    · subst eq
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq,
                 List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · intro h; left; exact h.symm
      · rintro (rfl | hmem)
        · rfl
        · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(k0, v), hmem, rfl⟩)
    · have hne : (k0 == k) = false := beq_false_of_ne eq
      simp only [List.find?_cons, hne, List.mem_cons, Prod.mk.injEq]
      rw [ih hnd.2]
      constructor
      · intro h; right; exact h
      · rintro (⟨h1, _⟩ | h)
        · exact False.elim (eq h1.symm)
        · exact h

theorem lookup_eq_some_iff (m : ContribMap K V) {k : K} {v : V} :
    lookup m k = some v ↔ (k, v) ∈ m.entries :=
  lookup_find_some_iff m.nodupKeys

theorem lookup_isSome_iff_mem_dom (m : ContribMap K V) (k : K) :
    (lookup m k).isSome ↔ k ∈ dom m := by
  constructor
  · intro h
    cases hl : lookup m k with
    | none => simp [hl] at h
    | some v =>
      exact List.mem_map.mpr ⟨(k, v), (lookup_eq_some_iff m).mp hl, rfl⟩
  · intro h
    obtain ⟨⟨k', v⟩, hmem, rfl⟩ := List.mem_map.mp h
    have hl : lookup m k' = some v := (lookup_eq_some_iff m).mpr hmem
    simp [hl]

theorem lookup_empty (k : K) : lookup (empty : ContribMap K V) k = none := rfl

theorem disjointBool_iff (m₁ m₂ : ContribMap K V) :
    disjointBool m₁ m₂ = true ↔ Disjoint m₁ m₂ := by
  unfold disjointBool Disjoint
  simp only [List.all_eq_true]
  constructor
  · intro h k ⟨h1, h2⟩
    cases hl1 : lookup m₁ k with
    | none => simp [hl1] at h1
    | some v1 =>
      have hmem := (lookup_eq_some_iff m₁).mp hl1
      have hnone := h (k, v1) hmem
      cases hl2 : lookup m₂ k with
      | none => simp [hl2] at h2
      | some v2 => simp [hl2] at hnone
  · intro h ⟨k, v⟩ hmem
    have hl1 : lookup m₁ k = some v := (lookup_eq_some_iff m₁).mpr hmem
    cases hl2 : lookup m₂ k with
    | none => rfl
    | some v2 =>
      exfalso
      exact h k ⟨by simp [hl1], by simp [hl2]⟩

private theorem nodup_append_of_disjoint (m₁ m₂ : ContribMap K V) (hd : Disjoint m₁ m₂) :
    ((m₁.entries ++ m₂.entries).map Prod.fst).Nodup := by
  rw [List.map_append, List.nodup_append]
  refine ⟨m₁.nodupKeys, m₂.nodupKeys, ?_⟩
  intro k hk1 k' hk2 eq
  subst eq
  have h1 := (lookup_isSome_iff_mem_dom m₁ k).mpr hk1
  have h2 := (lookup_isSome_iff_mem_dom m₂ k).mpr hk2
  exact hd k ⟨h1, h2⟩

/-- Partial disjoint union (`combine`). Defined iff `Disjoint m₁ m₂`. -/
def combine (m₁ m₂ : ContribMap K V) : Option (ContribMap K V) :=
  if h : disjointBool m₁ m₂ = true then
    some ⟨m₁.entries ++ m₂.entries, nodup_append_of_disjoint m₁ m₂ ((disjointBool_iff m₁ m₂).mp h)⟩
  else
    none

/-- Exact domain subtraction: removes every key listed in `ks`. -/
def subtract (m : ContribMap K V) (ks : List K) : ContribMap K V :=
  ⟨m.entries.filter (fun p => !(p.1 ∈ ks)), by
    have hsub : ((m.entries.filter (fun p => !(p.1 ∈ ks))).map Prod.fst).Sublist (m.entries.map Prod.fst) :=
      (List.filter_sublist).map Prod.fst
    exact m.nodupKeys.sublist hsub⟩

theorem lookup_combine_some {m₁ m₂ m : ContribMap K V} (hc : combine m₁ m₂ = some m) (k : K) :
    lookup m k = (lookup m₁ k).orElse (fun _ => lookup m₂ k) := by
  unfold combine at hc
  split at hc
  · rename_i hd
    cases hc
    cases hl1 : lookup m₁ k with
    | some v =>
      have hmem : (k, v) ∈ m₁.entries := (lookup_eq_some_iff m₁).mp hl1
      have hmem' : (k, v) ∈ m₁.entries ++ m₂.entries := List.mem_append_left _ hmem
      exact (lookup_eq_some_iff _).mpr hmem'
    | none =>
      cases hl2 : lookup m₂ k with
      | some v =>
        have hmem : (k, v) ∈ m₂.entries := (lookup_eq_some_iff m₂).mp hl2
        have hmem' : (k, v) ∈ m₁.entries ++ m₂.entries := List.mem_append_right _ hmem
        exact (lookup_eq_some_iff _).mpr hmem'
      | none =>
        cases hl : lookup ⟨m₁.entries ++ m₂.entries, _⟩ k with
        | none => rfl
        | some v =>
          have hmem := (lookup_eq_some_iff _).mp hl
          rcases List.mem_append.mp hmem with h1 | h2
          · have := (lookup_eq_some_iff m₁).mpr h1; rw [hl1] at this; cases this
          · have := (lookup_eq_some_iff m₂).mpr h2; rw [hl2] at this; cases this
  · cases hc

theorem lookup_subtract (m : ContribMap K V) (ks : List K) (k : K) :
    lookup (subtract m ks) k = if k ∈ ks then none else lookup m k := by
  by_cases hk : k ∈ ks
  · simp only [if_pos hk]
    cases hl : lookup (subtract m ks) k with
    | none => rfl
    | some v =>
      have hmem := (lookup_eq_some_iff (subtract m ks)).mp hl
      simp [subtract, hk] at hmem
  · simp only [if_neg hk]
    cases hl : lookup m k with
    | some v =>
      have hmem := (lookup_eq_some_iff m).mp hl
      apply (lookup_eq_some_iff (subtract m ks)).mpr
      exact List.mem_filter.mpr ⟨hmem, by simp [hk]⟩
    | none =>
      cases hl' : lookup (subtract m ks) k with
      | none => rfl
      | some v =>
        have hmem := (lookup_eq_some_iff (subtract m ks)).mp hl'
        have horig := (List.mem_filter.mp hmem).1
        have := (lookup_eq_some_iff m).mpr horig
        rw [hl] at this; cases this

/-! ### PCM & Setoid Laws -/

/-- Law 1a: Separation respects extensional equivalence. -/
theorem disjoint_congr {m₁ m₁' m₂ m₂' : ContribMap K V}
    (h₁ : m₁ ≈ m₁') (h₂ : m₂ ≈ m₂') : Disjoint m₁ m₂ ↔ Disjoint m₁' m₂' := by
  unfold Disjoint
  constructor <;> intro h k ⟨a, b⟩
  · exact h k ⟨by rw [h₁ k]; exact a, by rw [h₂ k]; exact b⟩
  · exact h k ⟨by rw [← h₁ k]; exact a, by rw [← h₂ k]; exact b⟩

/-- Law 1b: `subtract` respects extensional equivalence. -/
theorem subtract_congr {m₁ m₂ : ContribMap K V} (h : m₁ ≈ m₂) (ks : List K) :
    subtract m₁ ks ≈ subtract m₂ ks := by
  intro k
  rw [lookup_subtract, lookup_subtract, h k]

/-- Law 3: Separation characterizes `combine` definedness. -/
theorem combine_isSome_iff (m₁ m₂ : ContribMap K V) :
    (combine m₁ m₂).isSome ↔ Disjoint m₁ m₂ := by
  unfold combine
  by_cases h : disjointBool m₁ m₂ = true
  · simp [h, (disjointBool_iff m₁ m₂).mp h]
  · simp [h]
    intro hd
    exact h ((disjointBool_iff m₁ m₂).mpr hd)

theorem combine_eq_none_iff (m₁ m₂ : ContribMap K V) :
    combine m₁ m₂ = none ↔ ¬ Disjoint m₁ m₂ := by
  have h := combine_isSome_iff m₁ m₂
  cases hc : combine m₁ m₂ with
  | none =>
    simp [hc] at h
    exact ⟨fun _ => h, fun _ => rfl⟩
  | some _ =>
    simp [hc] at h
    constructor
    · intro h0; cases h0
    · intro hn; exact False.elim (hn h)

/-- Law 1c: `combine` respects extensional equivalence in both definedness and output. -/
theorem combine_congr {m₁ m₁' m₂ m₂' : ContribMap K V}
    (h₁ : m₁ ≈ m₁') (h₂ : m₂ ≈ m₂') :
    ((combine m₁ m₂).isSome ↔ (combine m₁' m₂').isSome) ∧
    ∀ a b, combine m₁ m₂ = some a → combine m₁' m₂' = some b → a ≈ b := by
  constructor
  · rw [combine_isSome_iff, combine_isSome_iff, disjoint_congr h₁ h₂]
  · intro a b ha hb k
    rw [lookup_combine_some ha k, lookup_combine_some hb k, h₁ k, h₂ k]

/-- Law 2a: Left identity. -/
theorem combine_empty_left (m : ContribMap K V) :
    ∃ m', combine empty m = some m' ∧ m' ≈ m := by
  have hd : Disjoint empty m := fun k ⟨h1, _⟩ => by simp [lookup_empty] at h1
  cases hc : combine empty m with
  | none => exact False.elim (((combine_eq_none_iff empty m).mp hc) hd)
  | some m' =>
    refine ⟨m', rfl, fun k => ?_⟩
    rw [lookup_combine_some hc k, lookup_empty]
    rfl

/-- Law 2b: Right identity. -/
theorem combine_empty_right (m : ContribMap K V) :
    ∃ m', combine m empty = some m' ∧ m' ≈ m := by
  have hd : Disjoint m empty := fun k ⟨_, h2⟩ => by simp [lookup_empty] at h2
  cases hc : combine m empty with
  | none => exact False.elim (((combine_eq_none_iff m empty).mp hc) hd)
  | some m' =>
    refine ⟨m', rfl, fun k => ?_⟩
    rw [lookup_combine_some hc k, lookup_empty]
    cases lookup m k <;> rfl

/-- Law 4: Commutativity in definedness and extensional output. -/
theorem combine_comm (m₁ m₂ : ContribMap K V) :
    ((combine m₁ m₂).isSome ↔ (combine m₂ m₁).isSome) ∧
    ∀ a b, combine m₁ m₂ = some a → combine m₂ m₁ = some b → a ≈ b := by
  have hdisj : Disjoint m₁ m₂ ↔ Disjoint m₂ m₁ :=
    ⟨fun h k ⟨b, a⟩ => h k ⟨a, b⟩, fun h k ⟨a, b⟩ => h k ⟨b, a⟩⟩
  refine ⟨by rw [combine_isSome_iff, combine_isSome_iff, hdisj], ?_⟩
  intro a b ha hb k
  have hd : Disjoint m₁ m₂ := (combine_isSome_iff m₁ m₂).mp (by simp [ha])
  rw [lookup_combine_some ha k, lookup_combine_some hb k]
  cases h1 : lookup m₁ k with
  | none => cases lookup m₂ k <;> rfl
  | some v1 =>
    cases h2 : lookup m₂ k with
    | none => rfl
    | some v2 => exact False.elim (hd k ⟨by simp [h1], by simp [h2]⟩)

/-- Law 5: Associativity in definedness and extensional output. -/
theorem combine_assoc (m₁ m₂ m₃ : ContribMap K V) :
    (((combine m₁ m₂).bind (fun m₁₂ => combine m₁₂ m₃)).isSome ↔
     ((combine m₂ m₃).bind (fun m₂₃ => combine m₁ m₂₃)).isSome) ∧
    ∀ a b,
      (combine m₁ m₂).bind (fun m₁₂ => combine m₁₂ m₃) = some a →
      (combine m₂ m₃).bind (fun m₂₃ => combine m₁ m₂₃) = some b →
      a ≈ b := by
  have hiff : ((combine m₁ m₂).bind (fun m₁₂ => combine m₁₂ m₃)).isSome ↔
      Disjoint m₁ m₂ ∧ Disjoint m₁ m₃ ∧ Disjoint m₂ m₃ := by
    cases h12 : combine m₁ m₂ with
    | none =>
      simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
      intro ⟨hd12, _, _⟩
      exact (combine_eq_none_iff m₁ m₂).mp h12 hd12
    | some m12 =>
      have hd12 : Disjoint m₁ m₂ := (combine_isSome_iff m₁ m₂).mp (by simp [h12])
      simp only [Option.bind_some, combine_isSome_iff]
      constructor
      · intro hd123
        refine ⟨hd12, ?_, ?_⟩
        · intro k ⟨h1, h3⟩
          apply hd123 k
          refine ⟨?_, h3⟩
          rw [lookup_combine_some h12 k]
          cases hl1 : lookup m₁ k with
          | none => simp [hl1] at h1
          | some _ => simp
        · intro k ⟨h2, h3⟩
          apply hd123 k
          refine ⟨?_, h3⟩
          rw [lookup_combine_some h12 k]
          cases hl1 : lookup m₁ k with
          | some _ => simp
          | none => simpa using h2
      · intro ⟨_, hd13, hd23⟩ k ⟨h12k, h3k⟩
        rw [lookup_combine_some h12 k] at h12k
        cases hl1 : lookup m₁ k with
        | some _ => exact hd13 k ⟨by simp [hl1], h3k⟩
        | none =>
          rw [hl1] at h12k
          exact hd23 k ⟨by simpa using h12k, h3k⟩
  have hiff2 : ((combine m₂ m₃).bind (fun m₂₃ => combine m₁ m₂₃)).isSome ↔
      Disjoint m₁ m₂ ∧ Disjoint m₁ m₃ ∧ Disjoint m₂ m₃ := by
    cases h23 : combine m₂ m₃ with
    | none =>
      simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff]
      intro ⟨_, _, hd23⟩
      exact (combine_eq_none_iff m₂ m₃).mp h23 hd23
    | some m23 =>
      have hd23 : Disjoint m₂ m₃ := (combine_isSome_iff m₂ m₃).mp (by simp [h23])
      simp only [Option.bind_some, combine_isSome_iff]
      constructor
      · intro hd1_23
        refine ⟨?_, ?_, hd23⟩
        · intro k ⟨h1, h2⟩
          apply hd1_23 k
          refine ⟨h1, ?_⟩
          rw [lookup_combine_some h23 k]
          cases hl2 : lookup m₂ k with
          | none => simp [hl2] at h2
          | some _ => simp
        · intro k ⟨h1, h3⟩
          apply hd1_23 k
          refine ⟨h1, ?_⟩
          rw [lookup_combine_some h23 k]
          cases hl2 : lookup m₂ k with
          | some _ => simp
          | none => simpa using h3
      · intro ⟨hd12, hd13, _⟩ k ⟨h1k, h23k⟩
        rw [lookup_combine_some h23 k] at h23k
        cases hl2 : lookup m₂ k with
        | some _ => exact hd12 k ⟨h1k, by simp [hl2]⟩
        | none =>
          rw [hl2] at h23k
          exact hd13 k ⟨h1k, by simpa using h23k⟩
  refine ⟨by rw [hiff, hiff2], ?_⟩
  intro a b ha hb k
  cases h12 : combine m₁ m₂ with
  | none => rw [h12] at ha; cases ha
  | some m12 =>
    rw [h12, Option.bind_some] at ha
    cases h23 : combine m₂ m₃ with
    | none => rw [h23] at hb; cases hb
    | some m23 =>
      rw [h23, Option.bind_some] at hb
      rw [lookup_combine_some ha k, lookup_combine_some h12 k,
          lookup_combine_some hb k, lookup_combine_some h23 k]
      cases lookup m₁ k <;> cases lookup m₂ k <;> rfl

/-- Law 6a: Exact left cancellation (recovery). -/
theorem subtract_combine_left {m₁ m₂ m : ContribMap K V} (hc : combine m₁ m₂ = some m) :
    subtract m (dom m₁) ≈ m₂ := by
  have hd : Disjoint m₁ m₂ := (combine_isSome_iff m₁ m₂).mp (by simp [hc])
  intro k
  rw [lookup_subtract, lookup_combine_some hc k]
  by_cases hmem : k ∈ dom m₁
  · rw [if_pos hmem]
    have h1 := (lookup_isSome_iff_mem_dom m₁ k).mpr hmem
    cases h2 : lookup m₂ k with
    | none => rfl
    | some _ => exact False.elim (hd k ⟨h1, by simp [h2]⟩)
  · rw [if_neg hmem]
    have h1 : lookup m₁ k = none := by
      cases hl : lookup m₁ k with
      | none => rfl
      | some _ => exact False.elim (hmem ((lookup_isSome_iff_mem_dom m₁ k).mp (by simp [hl])))
    rw [h1]; rfl

/-- Law 6b: Exact right cancellation (recovery). -/
theorem subtract_combine_right {m₁ m₂ m : ContribMap K V} (hc : combine m₁ m₂ = some m) :
    subtract m (dom m₂) ≈ m₁ := by
  have hd : Disjoint m₁ m₂ := (combine_isSome_iff m₁ m₂).mp (by simp [hc])
  intro k
  rw [lookup_subtract, lookup_combine_some hc k]
  by_cases hmem : k ∈ dom m₂
  · rw [if_pos hmem]
    have h2 := (lookup_isSome_iff_mem_dom m₂ k).mpr hmem
    cases h1 : lookup m₁ k with
    | none => rfl
    | some _ => exact False.elim (hd k ⟨by simp [h1], h2⟩)
  · rw [if_neg hmem]
    have h2 : lookup m₂ k = none := by
      cases hl : lookup m₂ k with
      | none => rfl
      | some _ => exact False.elim (hmem ((lookup_isSome_iff_mem_dom m₂ k).mp (by simp [hl])))
    rw [h2]
    cases lookup m₁ k <;> rfl

/-- Law 7: Cross-contribution commutation: adding `a`, then `b`, then subtracting `a`
recovers `combine s b` for any pairwise disjoint `s, a, b`. -/
theorem combine_subtract_commute {s a b sa sab sb : ContribMap K V}
    (hsa : combine s a = some sa)
    (hsab : combine sa b = some sab)
    (hsb : combine s b = some sb) :
    subtract sab (dom a) ≈ sb := by
  have hd_sa : Disjoint s a := (combine_isSome_iff s a).mp (by simp [hsa])
  have hd_sab : Disjoint sa b := (combine_isSome_iff sa b).mp (by simp [hsab])
  intro k
  rw [lookup_subtract, lookup_combine_some hsab k, lookup_combine_some hsa k, lookup_combine_some hsb k]
  by_cases ha : k ∈ dom a
  · rw [if_pos ha]
    have hak : (lookup a k).isSome := (lookup_isSome_iff_mem_dom a k).mpr ha
    have hsk : lookup s k = none := by
      cases hs : lookup s k with
      | none => rfl
      | some _ => exact False.elim (hd_sa k ⟨by simp [hs], hak⟩)
    have hbk : lookup b k = none := by
      cases hb : lookup b k with
      | none => rfl
      | some _ =>
        apply False.elim (hd_sab k ⟨?_, by simp [hb]⟩)
        rw [lookup_combine_some hsa k, hsk]; simpa using hak
    rw [hsk, hbk]; rfl
  · rw [if_neg ha]
    have hak : lookup a k = none := by
      cases hl : lookup a k with
      | none => rfl
      | some _ => exact False.elim (ha ((lookup_isSome_iff_mem_dom a k).mp (by simp [hl])))
    rw [hak]
    cases lookup s k <;> cases lookup b k <;> rfl

end CorePCM

section DisjointSlot

variable {SlotKey LayerId K V : Type} [DecidableEq K]

/-- Structured diagnostic error for `:ownership :disjoint` slots with exact provenance. -/
inductive DisjointError (SlotKey LayerId K : Type) where
  | disjointOpForbidden (target : SlotKey) (rank : Rank)
  | invalidEntry (target : SlotKey) (key : K) (rank : Rank)
  | keyConflict (target : SlotKey) (key : K) (priorOwner : Option LayerId) (rank : Rank)
  deriving DecidableEq, Repr

def DisjointError.rank : DisjointError SlotKey LayerId K → Rank
  | .disjointOpForbidden _ r => r
  | .invalidEntry _ _ r => r
  | .keyConflict _ _ _ r => r

/-- A layer targeting a `:ownership :disjoint` slot (`isUnique = false` models an illegal
ordinary `:assoc`/`:merge`/`:transform` layer). -/
structure DisjointLayer (LayerId K V : Type) where
  id : LayerId
  rank : Rank
  isUnique : Bool := true
  contrib : ContribMap K V

/-- Canonical insertion sort of map entries by `keyLt` so multi-error contributions select
the exact same first offending key in Lean and Clojure. -/
def insertEntryBy (keyLt : K → K → Bool) (p : K × V) : List (K × V) → List (K × V)
  | [] => [p]
  | q :: qs => if keyLt p.1 q.1 then p :: q :: qs else q :: insertEntryBy keyLt p qs

def sortEntriesBy (keyLt : K → K → Bool) : List (K × V) → List (K × V)
  | [] => []
  | p :: ps => insertEntryBy keyLt p (sortEntriesBy keyLt ps)

omit [DecidableEq K] in
private theorem mem_insertEntryBy {keyLt : K → K → Bool} {p q : K × V} {xs : List (K × V)} :
    q ∈ insertEntryBy keyLt p xs ↔ q = p ∨ q ∈ xs := by
  induction xs with
  | nil => simp [insertEntryBy]
  | cons y ys ih =>
    unfold insertEntryBy
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h)
        · exact .inr (.inl rfl)
        · exact .inl rfl
        · exact .inr (.inr h)
      · rintro (rfl | rfl | h)
        · exact .inr (.inl rfl)
        · exact .inl rfl
        · exact .inr (.inr h)

omit [DecidableEq K] in
theorem mem_sortEntriesBy {keyLt : K → K → Bool} {p : K × V} {xs : List (K × V)} :
    p ∈ sortEntriesBy keyLt xs ↔ p ∈ xs := by
  induction xs with
  | nil => simp [sortEntriesBy]
  | cons y ys ih => simp [sortEntriesBy, mem_insertEntryBy, ih]

/-- Fixed underlying `CordisHost.Slot.Options` for a `:ownership :disjoint` slot:
modifiable (so `layerOp` does not decline), no constraint rewrite, trivial whole-map `accepts`. -/
def fixedDisjointOpts : CordisHost.Slot.Options (ContribMap K V) :=
  { accepts := fun _ => true, unmodifiable := false, allowConstraintRewrite := false }

/-- Validate and combine one `DisjointLayer` in deterministic precedence order:
1. `.disjointOpForbidden`
2. `.invalidEntry` (first `keyLt`-sorted invalid entry)
3. `.keyConflict` (first `keyLt`-sorted colliding key, reporting exact `priorOwner`) -/
def applyDisjointLayer
    (target : SlotKey)
    (keyLt : K → K → Bool)
    (entryAccepts : K → V → Bool)
    (acc : ContribMap K V)
    (owners : K → Option LayerId)
    (l : DisjointLayer LayerId K V) :
    Except (DisjointError SlotKey LayerId K) (ContribMap K V × (K → Option LayerId)) :=
  if !l.isUnique then
    .error (.disjointOpForbidden target l.rank)
  else
    let sorted := sortEntriesBy keyLt l.contrib.entries
    match sorted.find? (fun p => !entryAccepts p.1 p.2) with
    | some p => .error (.invalidEntry target p.1 l.rank)
    | none =>
      match sorted.find? (fun p => (lookup acc p.1).isSome) with
      | some p => .error (.keyConflict target p.1 (owners p.1) l.rank)
      | none =>
        match combine acc l.contrib with
        | some acc' =>
          .ok (acc', fun k => if (lookup l.contrib k).isSome then some l.id else owners k)
        | none => .error (.disjointOpForbidden target l.rank)

/-- Sort `DisjointLayer`s strictly by `rankLt`. -/
def insertDisjointSorted (l : DisjointLayer LayerId K V) :
    List (DisjointLayer LayerId K V) → List (DisjointLayer LayerId K V)
  | [] => [l]
  | x :: xs => if rankLt l.rank x.rank then l :: x :: xs else x :: insertDisjointSorted l xs

def sortDisjointLayers : List (DisjointLayer LayerId K V) → List (DisjointLayer LayerId K V)
  | [] => []
  | x :: xs => insertDisjointSorted x (sortDisjointLayers xs)

/-- Fold an ordered list of `DisjointLayer`s from `(base, baseOwners)`. -/
def evalDisjointOrdered
    (target : SlotKey) (keyLt : K → K → Bool) (entryAccepts : K → V → Bool)
    (acc : ContribMap K V) (owners : K → Option LayerId) :
    List (DisjointLayer LayerId K V) →
    Except (DisjointError SlotKey LayerId K) (ContribMap K V)
  | [] => .ok acc
  | l :: ls =>
    match applyDisjointLayer target keyLt entryAccepts acc owners l with
    | .ok (acc', owners') => evalDisjointOrdered target keyLt entryAccepts acc' owners' ls
    | .error e => .error e

/-- Full evaluation of a `:ownership :disjoint` slot over a base map and indexed layers. -/
def evalDisjointSlot
    (target : SlotKey) (keyLt : K → K → Bool) (entryAccepts : K → V → Bool)
    (base : ContribMap K V) (layers : List (DisjointLayer LayerId K V)) :
    Except (DisjointError SlotKey LayerId K) (ContribMap K V) :=
  evalDisjointOrdered target keyLt entryAccepts base (fun _ => none) (sortDisjointLayers layers)

/-- Convert a `DisjointLayer` into a `CordisHost.Slot.Layer` returning `none` on any
`DisjointError` (matching `CordisHost.Slot.applyLayer` returning `.err .failed (some rank)`). -/
def toSlotLayer (entryAccepts : K → V → Bool) (l : DisjointLayer LayerId K V) :
    CordisHost.Slot.Layer LayerId (ContribMap K V) :=
  { id := l.id
    rank := l.rank
    transform := fun acc =>
      if !l.isUnique then none
      else if l.contrib.entries.any (fun p => !entryAccepts p.1 p.2) then none
      else combine acc l.contrib
    replaceAccepts := none }

/-- Exact projection from `Except DisjointError` to `CordisHost.Slot.EvalResult`:
maps `.error e` literally to `.err .failed (some e.rank)`, matching `Slot.applyLayer`. -/
def projectToSlotResult :
    Except (DisjointError SlotKey LayerId K) (ContribMap K V) →
    CordisHost.Slot.EvalResult (ContribMap K V)
  | .ok m => .ok m fixedDisjointOpts
  | .error e => .err .failed (some e.rank)

private theorem applyDisjointLayer_ok_iff
    {target : SlotKey} {keyLt : K → K → Bool} {entryAccepts : K → V → Bool}
    {acc : ContribMap K V} {owners : K → Option LayerId} {l : DisjointLayer LayerId K V} :
    (∃ res, applyDisjointLayer target keyLt entryAccepts acc owners l = .ok res) ↔
      l.isUnique = true ∧
      (∀ p ∈ l.contrib.entries, entryAccepts p.1 p.2 = true) ∧
      Disjoint acc l.contrib := by
  unfold applyDisjointLayer
  by_cases hu : l.isUnique = true
  · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hinv : (sortEntriesBy keyLt l.contrib.entries).find? (fun p => !entryAccepts p.1 p.2) with
    | some p =>
      have hmem : p ∈ l.contrib.entries := mem_sortEntriesBy.mp (List.mem_of_find?_eq_some hinv)
      have hbad : entryAccepts p.1 p.2 = false := by
        have hs := List.find?_some (p := fun q : K × V => !entryAccepts q.1 q.2) hinv
        simpa using hs
      constructor
      · rintro ⟨_, h⟩; cases h
      · rintro ⟨_, hall, _⟩; have := hall p hmem; rw [hbad] at this; cases this
    | none =>
      have hall : ∀ p ∈ l.contrib.entries, entryAccepts p.1 p.2 = true := by
        intro p hp
        have hnone := List.find?_eq_none.mp hinv p (mem_sortEntriesBy.mpr hp)
        cases ha : entryAccepts p.1 p.2 <;> simp [ha] at hnone ⊢
      cases hcol : (sortEntriesBy keyLt l.contrib.entries).find? (fun p => (lookup acc p.1).isSome) with
      | some p =>
        have hmem : p ∈ l.contrib.entries := mem_sortEntriesBy.mp (List.mem_of_find?_eq_some hcol)
        have hacc : (lookup acc p.1).isSome := List.find?_some (p := fun q : K × V => (lookup acc q.1).isSome) hcol
        have hlp : lookup l.contrib p.1 = some p.2 := (lookup_eq_some_iff l.contrib).mpr hmem
        constructor
        · rintro ⟨_, h⟩; cases h
        · rintro ⟨_, _, hdisj⟩; exact False.elim (hdisj p.1 ⟨hacc, by simp [hlp]⟩)
      | none =>
        have hdisj : Disjoint acc l.contrib := by
          intro k ⟨hacc, hlc⟩
          cases hl : lookup l.contrib k with
          | none => simp [hl] at hlc
          | some v =>
            have hmem := (lookup_eq_some_iff l.contrib).mp hl
            have hnone := List.find?_eq_none.mp hcol (k, v) (mem_sortEntriesBy.mpr hmem)
            simp [hacc] at hnone
        cases hcomb : combine acc l.contrib with
        | none =>
          exfalso; exact (combine_eq_none_iff acc l.contrib).mp hcomb hdisj
        | some acc' =>
          exact ⟨fun _ => ⟨trivial, hall, hdisj⟩, fun _ => ⟨(acc', _), rfl⟩⟩
  · have huf : l.isUnique = false := by cases hl : l.isUnique <;> simp [hl] at hu ⊢
    simp [huf]

private theorem applyDisjointLayer_eq_slot
    {target : SlotKey} {keyLt : K → K → Bool} {entryAccepts : K → V → Bool}
    {acc : ContribMap K V} {owners : K → Option LayerId} {l : DisjointLayer LayerId K V} :
    match applyDisjointLayer target keyLt entryAccepts acc owners l with
    | .ok (acc', _) => CordisHost.Slot.applyLayer fixedDisjointOpts acc (toSlotLayer entryAccepts l) = .ok acc' fixedDisjointOpts
    | .error e => CordisHost.Slot.applyLayer fixedDisjointOpts acc (toSlotLayer entryAccepts l) = .err .failed (some e.rank) := by
  have hiff := @applyDisjointLayer_ok_iff SlotKey LayerId K V _ target keyLt entryAccepts acc owners l
  cases hap : applyDisjointLayer target keyLt entryAccepts acc owners l with
  | ok res =>
    rcases res with ⟨acc', owners'⟩
    obtain ⟨hu, hall, hdisj⟩ := hiff.mp ⟨(acc', owners'), hap⟩
    have hnone_any : l.contrib.entries.any (fun p => !entryAccepts p.1 p.2) = false := by
      cases hany : l.contrib.entries.any (fun p => !entryAccepts p.1 p.2) with
      | false => rfl
      | true =>
        obtain ⟨p, hp, hbad⟩ := List.any_eq_true.mp hany
        have := hall p hp; simp [this] at hbad
    unfold applyDisjointLayer at hap
    simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hap
    cases hinv : (sortEntriesBy keyLt l.contrib.entries).find? (fun p => !entryAccepts p.1 p.2) with
    | some _ => rw [hinv] at hap; cases hap
    | none =>
      rw [hinv] at hap
      cases hcol : (sortEntriesBy keyLt l.contrib.entries).find? (fun p => (lookup acc p.1).isSome) with
      | some _ => rw [hcol] at hap; cases hap
      | none =>
        rw [hcol] at hap
        cases hcomb : combine acc l.contrib with
        | none => rw [hcomb] at hap; cases hap
        | some acc'' =>
          rw [hcomb] at hap
          have heq : acc'' = acc' := by cases hap; rfl
          subst heq
          simp [CordisHost.Slot.applyLayer, toSlotLayer, fixedDisjointOpts, hu, hnone_any, hcomb]
  | error e =>
    have hrank : e.rank = l.rank := by
      unfold applyDisjointLayer at hap
      by_cases hu : l.isUnique = true
      · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hap
        cases hinv : (sortEntriesBy keyLt l.contrib.entries).find? (fun p => !entryAccepts p.1 p.2) with
        | some _ => rw [hinv] at hap; cases hap; rfl
        | none =>
          rw [hinv] at hap
          cases hcol : (sortEntriesBy keyLt l.contrib.entries).find? (fun p => (lookup acc p.1).isSome) with
          | some _ => rw [hcol] at hap; cases hap; rfl
          | none =>
            rw [hcol] at hap
            cases hcomb : combine acc l.contrib with
            | some _ => rw [hcomb] at hap; cases hap
            | none => rw [hcomb] at hap; cases hap; rfl
      · have huf : l.isUnique = false := by cases hl : l.isUnique <;> simp [hl] at hu ⊢
        simp [huf] at hap; cases hap; rfl
    have hnot : ¬ (l.isUnique = true ∧ (∀ p ∈ l.contrib.entries, entryAccepts p.1 p.2 = true) ∧ Disjoint acc l.contrib) := by
      intro hgood
      obtain ⟨res, hok⟩ := hiff.mpr hgood
      rw [hap] at hok; cases hok
    dsimp only
    rw [hrank]
    simp only [CordisHost.Slot.applyLayer, toSlotLayer, fixedDisjointOpts]
    by_cases hu : l.isUnique = true
    · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hany : l.contrib.entries.any (fun p => !entryAccepts p.1 p.2) = true
      · simp [hany]
      · have hny : l.contrib.entries.any (fun p => !entryAccepts p.1 p.2) = false := by
          cases hc : l.contrib.entries.any (fun p => !entryAccepts p.1 p.2) with
          | false => rfl
          | true => exact False.elim (hany hc)
        have hall : ∀ p ∈ l.contrib.entries, entryAccepts p.1 p.2 = true := by
          intro p hp
          cases ha : entryAccepts p.1 p.2 with
          | true => rfl
          | false =>
            exfalso; apply hany; exact List.any_eq_true.mpr ⟨p, hp, by simp [ha]⟩
        have hndisj : ¬ Disjoint acc l.contrib := fun hd => hnot ⟨hu, hall, hd⟩
        simp [hny, (combine_eq_none_iff acc l.contrib).mpr hndisj]
    · have huf : l.isUnique = false := by cases hl : l.isUnique <;> simp [hl] at hu ⊢
      simp [huf]

/-- Exact projection agreement with `CordisHost.Slot.evalOrdered`. -/
theorem projectToSlotResult_eq_evalOrdered
    (target : SlotKey) (keyLt : K → K → Bool) (entryAccepts : K → V → Bool)
    (acc : ContribMap K V) (owners : K → Option LayerId)
    (ls : List (DisjointLayer LayerId K V)) :
    projectToSlotResult (evalDisjointOrdered target keyLt entryAccepts acc owners ls) =
      CordisHost.Slot.evalOrdered fixedDisjointOpts acc (ls.map (toSlotLayer entryAccepts)) := by
  induction ls generalizing acc owners with
  | nil => rfl
  | cons l ls ih =>
    simp only [evalDisjointOrdered, List.map_cons, CordisHost.Slot.evalOrdered]
    have hstep := @applyDisjointLayer_eq_slot SlotKey LayerId K V _ target keyLt entryAccepts acc owners l
    cases hap : applyDisjointLayer target keyLt entryAccepts acc owners l with
    | ok res =>
      rcases res with ⟨acc', owners'⟩
      rw [hap] at hstep
      rw [hstep]
      exact ih acc' owners'
    | error e =>
      rw [hap] at hstep
      rw [hstep]
      rfl

private theorem insertDisjointSorted_map
    (entryAccepts : K → V → Bool) (l : DisjointLayer LayerId K V) (ls : List (DisjointLayer LayerId K V)) :
    (insertDisjointSorted l ls).map (toSlotLayer entryAccepts) =
      CordisHost.Slot.insertSorted (toSlotLayer entryAccepts l) (ls.map (toSlotLayer entryAccepts)) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [insertDisjointSorted, List.map_cons, CordisHost.Slot.insertSorted, toSlotLayer]
    split <;> simp [ih, toSlotLayer]

private theorem sortDisjointLayers_map
    (entryAccepts : K → V → Bool) (ls : List (DisjointLayer LayerId K V)) :
    (sortDisjointLayers ls).map (toSlotLayer entryAccepts) =
      CordisHost.Slot.sortLayers (ls.map (toSlotLayer entryAccepts)) := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortDisjointLayers, List.map_cons, CordisHost.Slot.sortLayers]
    rw [insertDisjointSorted_map, ih]

/-- Theorem: `projectToSlotResult (evalDisjointSlot ...)` equals `CordisHost.Slot.recomputeSlot`
literally for every base map and every list of layers (matching `Slot.applyLayer` `.err .failed`). -/
theorem projectToSlotResult_eq_recomputeSlot
    (target : SlotKey) (keyLt : K → K → Bool) (entryAccepts : K → V → Bool)
    (base : ContribMap K V) (layers : List (DisjointLayer LayerId K V)) :
    projectToSlotResult (evalDisjointSlot target keyLt entryAccepts base layers) =
      CordisHost.Slot.recomputeSlot base fixedDisjointOpts (layers.map (toSlotLayer entryAccepts)) := by
  unfold evalDisjointSlot CordisHost.Slot.recomputeSlot
  have h1 : (fixedDisjointOpts (K := K) (V := V)).unmodifiable = false := rfl
  have h2 : (fixedDisjointOpts (K := K) (V := V)).accepts base = true := rfl
  simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
  rw [← sortDisjointLayers_map, projectToSlotResult_eq_evalOrdered]

/-- Exact validity predicate for an indexed family of `DisjointLayer`s over `base`:
every layer uses unique op, every entry satisfies `entryAccepts`, every layer is disjoint from
`base`, and distinct list positions have pairwise disjoint contributions. -/
def ValidDisjointFamily
    (entryAccepts : K → V → Bool) (base : ContribMap K V)
    (ls : List (DisjointLayer LayerId K V)) : Prop :=
  (∀ l ∈ ls, l.isUnique = true ∧ (∀ p ∈ l.contrib.entries, entryAccepts p.1 p.2 = true) ∧ Disjoint base l.contrib) ∧
  ls.Pairwise (fun a b => Disjoint a.contrib b.contrib)

private theorem evalDisjointOrdered_ok_iff_aux
    (target : SlotKey) (keyLt : K → K → Bool) (entryAccepts : K → V → Bool)
    (acc : ContribMap K V) (owners : K → Option LayerId)
    (ls : List (DisjointLayer LayerId K V)) :
    (∃ m, evalDisjointOrdered target keyLt entryAccepts acc owners ls = .ok m) ↔
      ValidDisjointFamily entryAccepts acc ls := by
  induction ls generalizing acc owners with
  | nil =>
    simp [evalDisjointOrdered, ValidDisjointFamily]
  | cons l ls ih =>
    simp only [evalDisjointOrdered, ValidDisjointFamily, List.pairwise_cons]
    have h1 := @applyDisjointLayer_ok_iff SlotKey LayerId K V _ target keyLt entryAccepts acc owners l
    cases hap : applyDisjointLayer target keyLt entryAccepts acc owners l with
    | error e =>
      constructor
      · rintro ⟨_, h⟩; cases h
      · rintro ⟨hall, _⟩
        have hl := hall l (.head _)
        obtain ⟨res, hok⟩ := h1.mpr hl
        rw [hap] at hok; cases hok
    | ok res =>
      rcases res with ⟨acc', owners'⟩
      obtain ⟨hu, hacc, hdisj⟩ := h1.mp ⟨(acc', owners'), hap⟩
      have hcomb : combine acc l.contrib = some acc' := by
        unfold applyDisjointLayer at hap
        simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hap
        cases hinv : (sortEntriesBy keyLt l.contrib.entries).find? (fun p => !entryAccepts p.1 p.2) with
        | some _ => rw [hinv] at hap; cases hap
        | none =>
          rw [hinv] at hap
          cases hcol : (sortEntriesBy keyLt l.contrib.entries).find? (fun p => (lookup acc p.1).isSome) with
          | some _ => rw [hcol] at hap; cases hap
          | none =>
            rw [hcol] at hap
            cases hc : combine acc l.contrib with
            | none => rw [hc] at hap; cases hap
            | some m' => rw [hc] at hap; cases hap; rfl
      rw [ih acc' owners']
      unfold ValidDisjointFamily
      constructor
      · rintro ⟨htail, hpw⟩
        refine ⟨?_, ?_, hpw⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨hu, hacc, hdisj⟩
          · obtain ⟨xu, xa, xd⟩ := htail x hx'
            refine ⟨xu, xa, fun k ⟨ha, hx0⟩ => xd k ⟨?_, hx0⟩⟩
            rw [lookup_combine_some hcomb k]
            cases hl0 : lookup acc k with
            | none => simp [hl0] at ha
            | some _ => simp
        · intro x hx
          obtain ⟨_, _, xd⟩ := htail x hx
          intro k ⟨hlk, hxk⟩
          apply xd k
          refine ⟨?_, hxk⟩
          rw [lookup_combine_some hcomb k]
          cases hl0 : lookup acc k with
          | some _ => simp
          | none => simpa using hlk
      · rintro ⟨hall, hdisj_l, hpw⟩
        refine ⟨?_, hpw⟩
        intro x hx
        obtain ⟨xu, xa, xd_acc⟩ := hall x (.tail _ hx)
        have xd_l := hdisj_l x hx
        refine ⟨xu, xa, fun k ⟨hacc', hxk⟩ => ?_⟩
        rw [lookup_combine_some hcomb k] at hacc'
        cases hl0 : lookup acc k with
        | some _ => exact xd_acc k ⟨by simp [hl0], hxk⟩
        | none =>
          rw [hl0] at hacc'
          exact xd_l k ⟨by simpa using hacc', hxk⟩

private theorem lookup_evalDisjointOrdered_ok
    {target : SlotKey} {keyLt : K → K → Bool} {entryAccepts : K → V → Bool}
    {acc m : ContribMap K V} {owners : K → Option LayerId}
    {ls : List (DisjointLayer LayerId K V)}
    (hok : evalDisjointOrdered target keyLt entryAccepts acc owners ls = .ok m)
    (k : K) (v : V) :
    (lookup m k = some v ↔
      lookup acc k = some v ∨ ∃ l ∈ ls, lookup l.contrib k = some v) := by
  induction ls generalizing acc owners with
  | nil =>
    simp [evalDisjointOrdered] at hok
    subst hok; simp
  | cons l ls ih =>
    simp only [evalDisjointOrdered] at hok
    cases hap : applyDisjointLayer target keyLt entryAccepts acc owners l with
    | error _ => rw [hap] at hok; cases hok
    | ok res =>
      rcases res with ⟨acc', owners'⟩
      rw [hap] at hok
      have hcomb : combine acc l.contrib = some acc' := by
        have h1 := (@applyDisjointLayer_ok_iff SlotKey LayerId K V _ target keyLt entryAccepts acc owners l).mp ⟨(acc', owners'), hap⟩
        unfold applyDisjointLayer at hap
        simp only [h1.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hap
        cases hinv : (sortEntriesBy keyLt l.contrib.entries).find? (fun p => !entryAccepts p.1 p.2) with
        | some _ => rw [hinv] at hap; cases hap
        | none =>
          rw [hinv] at hap
          cases hcol : (sortEntriesBy keyLt l.contrib.entries).find? (fun p => (lookup acc p.1).isSome) with
          | some _ => rw [hcol] at hap; cases hap
          | none =>
            rw [hcol] at hap
            cases hc : combine acc l.contrib with
            | none => rw [hc] at hap; cases hap
            | some _ => rw [hc] at hap; cases hap; rfl
      have hd : Disjoint acc l.contrib := (combine_isSome_iff acc l.contrib).mp (by simp [hcomb])
      rw [ih hok, lookup_combine_some hcomb k]
      constructor
      · rintro (hacc' | ⟨x, hx, hxk⟩)
        · cases hl0 : lookup acc k with
          | some v0 =>
            rw [hl0] at hacc'; cases hacc'; left; rfl
          | none =>
            rw [hl0] at hacc'; right; exact ⟨l, .head _, by simpa using hacc'⟩
        · right; exact ⟨x, .tail _ hx, hxk⟩
      · rintro (hacc | ⟨x, hx, hxk⟩)
        · left; rw [hacc]; rfl
        · rcases List.mem_cons.mp hx with rfl | hx'
          · left
            cases hl0 : lookup acc k with
            | none => simpa using hxk
            | some _ => exact False.elim (hd k ⟨by simp [hl0], by simp [hxk]⟩)
          · right; exact ⟨x, hx', hxk⟩

omit [DecidableEq K] in
private theorem perm_insertDisjointSorted (l : DisjointLayer LayerId K V)
    (ls : List (DisjointLayer LayerId K V)) :
    (insertDisjointSorted l ls).Perm (l :: ls) := by
  induction ls with
  | nil => exact .refl _
  | cons x xs ih =>
    unfold insertDisjointSorted
    split
    · exact .refl _
    · exact (List.Perm.cons x ih).trans (.swap l x xs)

omit [DecidableEq K] in
theorem sortDisjointLayers_perm (ls : List (DisjointLayer LayerId K V)) :
    (sortDisjointLayers ls).Perm ls := by
  induction ls with
  | nil => exact .nil
  | cons x xs ih =>
    exact (perm_insertDisjointSorted x _).trans (List.Perm.cons x ih)

private theorem validDisjointFamily_perm {entryAccepts : K → V → Bool} {base : ContribMap K V}
    {xs ys : List (DisjointLayer LayerId K V)} (hperm : xs.Perm ys) :
    ValidDisjointFamily entryAccepts base xs ↔ ValidDisjointFamily entryAccepts base ys := by
  unfold ValidDisjointFamily
  have hsym : ∀ {a b : DisjointLayer LayerId K V}, Disjoint a.contrib b.contrib → Disjoint b.contrib a.contrib :=
    fun h k ⟨b, a⟩ => h k ⟨a, b⟩
  constructor
  · rintro ⟨hall, hpw⟩
    exact ⟨fun l hl => hall l (hperm.mem_iff.mpr hl), (List.Perm.pairwise_iff hsym hperm).mp hpw⟩
  · rintro ⟨hall, hpw⟩
    exact ⟨fun l hl => hall l (hperm.mem_iff.mp hl), (List.Perm.pairwise_iff hsym hperm).mpr hpw⟩

/-- Iff characterization of `evalDisjointSlot` success: succeeds iff every layer is unique,
every entry satisfies `entryAccepts`, every layer is disjoint from `base`, and all layers
are pairwise disjoint across distinct indices. -/
theorem evalDisjointSlot_ok_iff
    (target : SlotKey) (keyLt : K → K → Bool) (entryAccepts : K → V → Bool)
    (base : ContribMap K V) (layers : List (DisjointLayer LayerId K V)) :
    (∃ m, evalDisjointSlot target keyLt entryAccepts base layers = .ok m) ↔
      ValidDisjointFamily entryAccepts base layers := by
  unfold evalDisjointSlot
  rw [evalDisjointOrdered_ok_iff_aux, validDisjointFamily_perm (sortDisjointLayers_perm layers)]

/-- Indexed permutation invariance: permuting an indexed family of layers (even with
arbitrary new ranks!) preserves success/failure and yields `≈`-equivalent maps on success. -/
theorem evalDisjointSlot_perm_invariant
    (target : SlotKey) (keyLt : K → K → Bool) (entryAccepts : K → V → Bool)
    (base : ContribMap K V) {xs ys : List (DisjointLayer LayerId K V)}
    (hperm : xs.Perm ys) :
    ((∃ m, evalDisjointSlot target keyLt entryAccepts base xs = .ok m) ↔
     (∃ m, evalDisjointSlot target keyLt entryAccepts base ys = .ok m)) ∧
    ∀ mx my,
      evalDisjointSlot target keyLt entryAccepts base xs = .ok mx →
      evalDisjointSlot target keyLt entryAccepts base ys = .ok my →
      mx ≈ my := by
  refine ⟨by rw [evalDisjointSlot_ok_iff, evalDisjointSlot_ok_iff, validDisjointFamily_perm hperm], ?_⟩
  intro mx my hx hy k
  have hpx := sortDisjointLayers_perm xs
  have hpy := sortDisjointLayers_perm ys
  cases hmx : lookup mx k with
  | some v =>
    have h1 := (lookup_evalDisjointOrdered_ok hx k v).mp hmx
    have h2 : lookup base k = some v ∨ ∃ l ∈ sortDisjointLayers ys, lookup l.contrib k = some v := by
      rcases h1 with hb | ⟨l, hl, hlk⟩
      · exact .inl hb
      · exact .inr ⟨l, hpy.mem_iff.mpr (hperm.mem_iff.mp (hpx.mem_iff.mp hl)), hlk⟩
    exact ((lookup_evalDisjointOrdered_ok hy k v).mpr h2).symm
  | none =>
    cases hmy : lookup my k with
    | none => rfl
    | some v =>
      have h1 := (lookup_evalDisjointOrdered_ok hy k v).mp hmy
      have h2 : lookup base k = some v ∨ ∃ l ∈ sortDisjointLayers xs, lookup l.contrib k = some v := by
        rcases h1 with hb | ⟨l, hl, hlk⟩
        · exact .inl hb
        · exact .inr ⟨l, hpx.mem_iff.mpr (hperm.mem_iff.mpr (hpy.mem_iff.mp hl)), hlk⟩
      have := (lookup_evalDisjointOrdered_ok hx k v).mpr h2
      rw [hmx] at this; cases this

/-- Exact layer removal: removing one layer `l` from a successful `evalDisjointSlot` always
succeeds and equals `subtract m (dom l.contrib)` up to extensional equivalence `≈`. -/
theorem evalDisjointSlot_remove_exact
    (target : SlotKey) (keyLt : K → K → Bool) (entryAccepts : K → V → Bool)
    (base : ContribMap K V) (l : DisjointLayer LayerId K V)
    (rest : List (DisjointLayer LayerId K V)) {m : ContribMap K V}
    (hok : evalDisjointSlot target keyLt entryAccepts base (l :: rest) = .ok m) :
    ∃ m', evalDisjointSlot target keyLt entryAccepts base rest = .ok m' ∧
      m' ≈ subtract m (dom l.contrib) := by
  have hv := (evalDisjointSlot_ok_iff target keyLt entryAccepts base (l :: rest)).mp ⟨m, hok⟩
  have hv_rest : ValidDisjointFamily entryAccepts base rest :=
    ⟨fun x hx => hv.1 x (.tail _ hx), (List.pairwise_cons.mp hv.2).2⟩
  obtain ⟨m', hok'⟩ := (evalDisjointSlot_ok_iff target keyLt entryAccepts base rest).mpr hv_rest
  refine ⟨m', hok', ?_⟩
  have hpx := sortDisjointLayers_perm (l :: rest)
  have hpr := sortDisjointLayers_perm rest
  have hd_bl : Disjoint base l.contrib := (hv.1 l (.head _)).2.2
  have hd_lr : ∀ x ∈ rest, Disjoint l.contrib x.contrib := (List.pairwise_cons.mp hv.2).1
  intro k
  rw [lookup_subtract]
  by_cases hdom : k ∈ dom l.contrib
  · rw [if_pos hdom]
    have hlk := (lookup_isSome_iff_mem_dom l.contrib k).mpr hdom
    cases hm' : lookup m' k with
    | none => rfl
    | some v =>
      rcases (lookup_evalDisjointOrdered_ok hok' k v).mp hm' with hb | ⟨x, hx, hxk⟩
      · exact False.elim (hd_bl k ⟨by simp [hb], hlk⟩)
      · exact False.elim (hd_lr x (hpr.mem_iff.mp hx) k ⟨hlk, by simp [hxk]⟩)
  · rw [if_neg hdom]
    have hlnone : lookup l.contrib k = none := by
      cases hl : lookup l.contrib k with
      | none => rfl
      | some _ => exact False.elim (hdom ((lookup_isSome_iff_mem_dom l.contrib k).mp (by simp [hl])))
    cases hm' : lookup m' k with
    | some v =>
      have h1 := (lookup_evalDisjointOrdered_ok hok' k v).mp hm'
      have h2 : lookup base k = some v ∨ ∃ x ∈ sortDisjointLayers (l :: rest), lookup x.contrib k = some v := by
        rcases h1 with hb | ⟨x, hx, hxk⟩
        · exact .inl hb
        · exact .inr ⟨x, hpx.mem_iff.mpr (.tail _ (hpr.mem_iff.mp hx)), hxk⟩
      exact ((lookup_evalDisjointOrdered_ok hok k v).mpr h2).symm
    | none =>
      cases hm : lookup m k with
      | none => rfl
      | some v =>
        rcases (lookup_evalDisjointOrdered_ok hok k v).mp hm with hb | ⟨x, hx, hxk⟩
        · have := (lookup_evalDisjointOrdered_ok hok' k v).mpr (.inl hb)
          rw [hm'] at this; cases this
        · rcases List.mem_cons.mp (hpx.mem_iff.mp hx) with rfl | hx'
          · rw [hlnone] at hxk; cases hxk
          · have := (lookup_evalDisjointOrdered_ok hok' k v).mpr
              (.inr ⟨x, hpr.mem_iff.mpr hx', hxk⟩)
            rw [hm'] at this; cases this

end DisjointSlot

end CordisHost.Separation

run_cmd Cordis.AxiomAudit.check `CordisHost.Separation
