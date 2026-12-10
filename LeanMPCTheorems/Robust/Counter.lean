module

public import LeanMPCTheorems.Robust.Finite

/-!
# The dual-rail counter `C_k` (D5.2); Theorem 5.2

States `Fin k × Bool`, with `p_i = (i, true)` ("bit `i` is 1") and `q_i = (i, false)`.
`enc(c) = { (i, testBit c i) : i < k }`. Theorem 5.2: `X_N = enc(min(N, 2^k − 1))` and
`N^r_S(C_k) = 2^k = 2^{n/2}` with `n = 2k`.

The key arithmetic fact is the carry rule `testBit_succ_eq`: bit `i` of `c + 1` is bit `i` of `c`,
flipped iff all lower bits of `c` are `1`.
-/

@[expose] public section

namespace MPC

namespace Counter

open Finset

/-- The carry rule: `bit_i(c+1) = ¬bit_i(c)` if all lower bits of `c` are `1`, else `bit_i(c)`. -/
theorem testBit_succ_eq (c i : ℕ) :
    (c + 1).testBit i =
      if (∀ j < i, c.testBit j = true) then !c.testBit i else c.testBit i := by
  induction i generalizing c with
  | zero =>
    rw [ite_eq_left fun j hj => absurd hj (Nat.not_lt_zero j)]
    rcases Nat.mod_two_eq_zero_or_one c with h | h
    · have h' : (c + 1) % 2 = 1 := by omega
      simp [Nat.testBit_zero, h, h']
    · have h' : (c + 1) % 2 = 0 := by omega
      simp [Nat.testBit_zero, h, h']
  | succ i ih =>
    rw [← Nat.testBit_div_two, ← Nat.testBit_div_two]
    rcases Nat.mod_two_eq_zero_or_one c with h | h
    · have hc : (c + 1) / 2 = c / 2 := by omega
      have h0 : c.testBit 0 = false := by simp [Nat.testBit_zero, h]
      rw [hc, ite_eq_right fun hall => by simpa [h0] using hall 0 (Nat.succ_pos i)]
    · have hc : (c + 1) / 2 = c / 2 + 1 := by omega
      have h0 : c.testBit 0 = true := by simp [Nat.testBit_zero, h]
      rw [hc, ih (c / 2)]
      have hiff : (∀ j < i, (c / 2).testBit j = true) ↔ (∀ j < i + 1, c.testBit j = true) := by
        constructor
        · intro hall j hj
          cases j with
          | zero => exact h0
          | succ j => rw [← Nat.testBit_div_two]; exact hall j (by omega)
        · intro hall j hj
          rw [Nat.testBit_div_two]
          exact hall (j + 1) (by omega)
      by_cases hA : ∀ j < i + 1, c.testBit j = true
      · rw [ite_eq_left (hiff.2 hA), ite_eq_left hA]
      · rw [ite_eq_right (mt hiff.1 hA), ite_eq_right hA]

variable (k : ℕ)

/-- D5.2: `enc(c) = { (i, testBit c i) : i < k }`. -/
def enc (c : ℕ) : Finset (Fin k × Bool) :=
  univ.image fun i => (i, c.testBit i)

/-- The states `p_j` for `j ∈ J`. -/
def ps (J : Finset (Fin k)) : Finset (Fin k × Bool) :=
  J.image fun j => (j, true)

/-- D5.2: the successor sets of `C_k`:
`succ(p_i) = { {p_0,…,p_{k−1}} } ∪ { {p_i, q_j} : j < i } ∪ { {q_i, p_0,…,p_{i−1}} }` and
`succ(q_i) = { {q_i, q_j} : j < i } ∪ { {p_0,…,p_i, q_m} : i < m < k }`. -/
def succSets : Fin k × Bool → Finset (Finset (Fin k × Bool))
  | (i, true) =>
    {ps k univ} ∪ ((univ.filter (· < i)).image fun j => {(i, true), (j, false)}) ∪
      {insert (i, false) (ps k (univ.filter (· < i)))}
  | (i, false) =>
    ((univ.filter (· < i)).image fun j => {(i, false), (j, false)}) ∪
      ((univ.filter (i < ·)).image fun m => insert (m, false) (ps k (univ.filter (· ≤ i))))

/-- D5.2: the dual-rail counter `C_k` (`k ≥ 1`), with `X_f = enc(0)`. -/
def system [NeZero k] : FinRobust (Fin k × Bool) where
  succ := succSets k
  ne := by
    rintro ⟨i, b⟩ S hS
    cases b
    · simp only [succSets, mem_union, mem_image, mem_filter, mem_univ, true_and] at hS
      rcases hS with ⟨j, -, rfl⟩ | ⟨m, -, rfl⟩
      · exact insert_nonempty _ _
      · exact insert_nonempty _ _
    · simp only [succSets, mem_union, mem_singleton, mem_image, mem_filter, mem_univ,
        true_and] at hS
      rcases hS with (rfl | ⟨j, -, rfl⟩) | rfl
      · exact ⟨(i, true), mem_image.2 ⟨i, mem_univ _, rfl⟩⟩
      · exact insert_nonempty _ _
      · exact insert_nonempty _ _
  Xf := enc k 0

variable {k}

theorem mem_enc {c : ℕ} {s : Fin k × Bool} : s ∈ enc k c ↔ s.2 = c.testBit s.1 := by
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := mem_image.1 h
    rfl
  · intro h
    exact mem_image.2 ⟨s.1, mem_univ _, Prod.ext rfl h.symm⟩

theorem ps_subset_enc {c : ℕ} {J : Finset (Fin k)} :
    ps k J ⊆ enc k c ↔ ∀ j ∈ J, c.testBit j = true := by
  simp only [ps, image_subset_iff, mem_enc]
  exact forall₂_congr fun _ _ => eq_comm

theorem pair_subset_enc {c : ℕ} {s t : Fin k × Bool} :
    ({s, t} : Finset (Fin k × Bool)) ⊆ enc k c ↔
      s.2 = c.testBit s.1 ∧ t.2 = c.testBit t.1 := by
  rw [insert_subset_iff, singleton_subset_iff, mem_enc, mem_enc]

/-- `CPre` at `p_i`. -/
theorem exists_succ_true (c : ℕ) (i : Fin k) :
    (∃ S ∈ succSets k (i, true), S ⊆ enc k c) ↔
      (∀ j : Fin k, c.testBit j = true) ∨
        (∃ j : Fin k, j < i ∧ c.testBit i = true ∧ c.testBit j = false) ∨
          (c.testBit i = false ∧ ∀ j : Fin k, j < i → c.testBit j = true) := by
  constructor
  · rintro ⟨S, hS, hSc⟩
    simp only [succSets, mem_union, mem_singleton, mem_image, mem_filter, mem_univ,
      true_and] at hS
    rcases hS with (rfl | ⟨j, hj, rfl⟩) | rfl
    · exact Or.inl fun j => ps_subset_enc.1 hSc j (mem_univ _)
    · obtain ⟨h1, h2⟩ := pair_subset_enc.1 hSc
      exact Or.inr (Or.inl ⟨j, hj, h1.symm, h2.symm⟩)
    · rw [insert_subset_iff, mem_enc, ps_subset_enc] at hSc
      exact Or.inr (Or.inr ⟨hSc.1.symm, fun j hj => hSc.2 j (by simpa using hj)⟩)
  · rintro (h | ⟨j, hj, h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨ps k univ, by simp [succSets], ps_subset_enc.2 fun j _ => h j⟩
    · refine ⟨{(i, true), (j, false)}, ?_, pair_subset_enc.2 ⟨h1.symm, h2.symm⟩⟩
      simp only [succSets, mem_union, mem_singleton, mem_image, mem_filter, mem_univ, true_and]
      exact Or.inl (Or.inr ⟨j, hj, rfl⟩)
    · refine ⟨insert (i, false) (ps k (univ.filter (· < i))), by simp [succSets], ?_⟩
      rw [insert_subset_iff, mem_enc, ps_subset_enc]
      exact ⟨h1.symm, fun j hj => h2 j (by simpa using hj)⟩

/-- `CPre` at `q_i`. -/
theorem exists_succ_false (c : ℕ) (i : Fin k) :
    (∃ S ∈ succSets k (i, false), S ⊆ enc k c) ↔
      (∃ j : Fin k, j < i ∧ c.testBit i = false ∧ c.testBit j = false) ∨
        (∃ m : Fin k, i < m ∧ c.testBit m = false ∧ ∀ j : Fin k, j ≤ i → c.testBit j = true) := by
  constructor
  · rintro ⟨S, hS, hSc⟩
    simp only [succSets, mem_union, mem_image, mem_filter, mem_univ, true_and] at hS
    rcases hS with ⟨j, hj, rfl⟩ | ⟨m, hm, rfl⟩
    · obtain ⟨h1, h2⟩ := pair_subset_enc.1 hSc
      exact Or.inl ⟨j, hj, h1.symm, h2.symm⟩
    · rw [insert_subset_iff, mem_enc, ps_subset_enc] at hSc
      exact Or.inr ⟨m, hm, hSc.1.symm, fun j hj => hSc.2 j (by simpa using hj)⟩
  · rintro (⟨j, hj, h1, h2⟩ | ⟨m, hm, h1, h2⟩)
    · refine ⟨{(i, false), (j, false)}, ?_, pair_subset_enc.2 ⟨h1.symm, h2.symm⟩⟩
      simp only [succSets, mem_union, mem_image, mem_filter, mem_univ, true_and]
      exact Or.inl ⟨j, hj, rfl⟩
    · refine ⟨insert (m, false) (ps k (univ.filter (· ≤ i))), ?_, ?_⟩
      · simp only [succSets, mem_union, mem_image, mem_filter, mem_univ, true_and]
        exact Or.inr ⟨m, hm, rfl⟩
      · rw [insert_subset_iff, mem_enc, ps_subset_enc]
        exact ⟨h1.symm, fun j hj => h2 j (by simpa using hj)⟩

/-- For `c < 2^k`: all bits `j < k` of `c` are `1` iff `c + 1 = 2^k`. -/
theorem all_ones_iff {c : ℕ} (hc : c < 2 ^ k) :
    (∀ j : Fin k, c.testBit j = true) ↔ ¬ c + 1 < 2 ^ k := by
  constructor
  · intro hall
    have hceq : c = 2 ^ k - 1 := by
      refine Nat.eq_of_testBit_eq fun j => ?_
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hj : j < k
      · rw [decide_eq_true hj]
        exact hall ⟨j, hj⟩
      · rw [decide_eq_false hj]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num)
          (by omega)))
    have := Nat.one_le_two_pow (n := k)
    omega
  · intro h j
    have hceq : c = 2 ^ k - 1 := by omega
    rw [hceq, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true j.isLt

theorem fin_forall_lt_iff {c : ℕ} (i : Fin k) :
    (∀ j : Fin k, j < i → c.testBit j = true) ↔ ∀ j < i.val, c.testBit j = true :=
  ⟨fun h j hj => h ⟨j, by omega⟩ hj, fun h j hj => h j hj⟩

/-- `CPre(enc c) = enc(c + 1)` for `c + 1 < 2^k`, and `CPre(enc c) = enc c` for `c = 2^k − 1`. -/
theorem cpre_enc [NeZero k] {c : ℕ} (hc : c < 2 ^ k) :
    (system k).cpre (enc k c) = enc k (if c + 1 < 2 ^ k then c + 1 else c) := by
  ext ⟨i, b⟩
  rw [FinRobust.mem_cpre, mem_enc]
  show (∃ S ∈ succSets k (i, b), S ⊆ enc k c) ↔
    b = (if c + 1 < 2 ^ k then c + 1 else c).testBit i
  by_cases hlt : c + 1 < 2 ^ k
  · rw [ite_eq_left hlt, testBit_succ_eq]
    have hnall : ¬ ∀ j : Fin k, c.testBit j = true := fun h => (all_ones_iff hc).1 h hlt
    obtain ⟨z, hz⟩ : ∃ z : Fin k, c.testBit z = false := by
      by_contra hne
      exact hnall fun j => by
        cases hb : c.testBit j
        · exact (hne ⟨j, hb⟩).elim
        · rfl
    have hlt' := fin_forall_lt_iff (c := c) i
    have hle : (∀ j : Fin k, j ≤ i → c.testBit j = true) ↔
        (∀ j < i.val, c.testBit j = true) ∧ c.testBit i = true := by
      constructor
      · intro h
        exact ⟨fun j hj => h ⟨j, by omega⟩ (le_of_lt hj), h i le_rfl⟩
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_or_eq_of_le (show j.val ≤ i.val from hj) with h | h
        · exact h1 j h
        · rw [show j = i from Fin.ext h]; exact h2
    have hnA : ¬ (∀ j < i.val, c.testBit j = true) → ∃ j : Fin k, j < i ∧ c.testBit j = false := by
      intro hA
      by_contra hne
      exact hA fun j hj => by
        cases hb : c.testBit j
        · exact (hne ⟨⟨j, by omega⟩, hj, hb⟩).elim
        · rfl
    have hR : ∀ v : Bool, (v = if (∀ j < i.val, c.testBit j = true) then !c.testBit i
        else c.testBit i) ↔ ((∀ j < i.val, c.testBit j = true) ∧ c.testBit i = !v) ∨
          (¬ (∀ j < i.val, c.testBit j = true) ∧ c.testBit i = v) := by
      intro v
      by_cases hA : ∀ j < i.val, c.testBit j = true
      · rw [ite_eq_left hA, eq_true hA]
        cases v <;> cases c.testBit i <;> simp
      · rw [ite_eq_right hA, eq_false hA]
        cases v <;> cases c.testBit i <;> simp
    have contra : ∀ {j : ℕ}, c.testBit j = false → c.testBit j = true → False :=
      fun h1 h2 => Bool.false_ne_true (h1.symm.trans h2)
    cases b
    · rw [exists_succ_false, hR]
      constructor
      · rintro (⟨j, hj, h1, h2⟩ | ⟨m, -, -, h2⟩)
        · exact Or.inr ⟨fun hA => contra h2 (hA j hj), h1⟩
        · exact Or.inl (hle.1 h2)
      · rintro (⟨hA, hb⟩ | ⟨hA, hb⟩)
        · have hall' := hle.2 ⟨hA, hb⟩
          refine Or.inr ⟨z, ?_, hz, hall'⟩
          by_contra hzi
          exact contra hz (hall' z (not_lt.1 hzi))
        · obtain ⟨j, hj, hjb⟩ := hnA hA
          exact Or.inl ⟨j, hj, hb, hjb⟩
    · rw [exists_succ_true, hR]
      constructor
      · rintro (hall | ⟨j, hj, h1, h2⟩ | ⟨h1, h2⟩)
        · exact (hnall hall).elim
        · exact Or.inr ⟨fun hA => contra h2 (hA j hj), h1⟩
        · exact Or.inl ⟨hlt'.1 h2, h1⟩
      · rintro (⟨hA, hb⟩ | ⟨hA, hb⟩)
        · exact Or.inr (Or.inr ⟨hb, hlt'.2 hA⟩)
        · obtain ⟨j, hj, hjb⟩ := hnA hA
          exact Or.inr (Or.inl ⟨j, hj, hb, hjb⟩)
  · rw [ite_eq_right hlt]
    have hall := (all_ones_iff hc).2 hlt
    cases b
    · rw [exists_succ_false]
      refine iff_of_false ?_ fun h => Bool.false_ne_true (h.trans (hall i))
      rintro (⟨j, -, h1, -⟩ | ⟨m, -, h1, -⟩)
      · exact Bool.false_ne_true (h1.symm.trans (hall i))
      · exact Bool.false_ne_true (h1.symm.trans (hall m))
    · rw [exists_succ_true]
      exact iff_of_true (Or.inl hall) (hall i).symm

/-- Theorem 5.2: for `C_k`, `X_N = enc(min(N, 2^k − 1))` for every `N`. -/
theorem orbit [NeZero k] (N : ℕ) : (system k).feas N = enc k (min N (2 ^ k - 1)) := by
  have hpos := Nat.one_le_two_pow (n := k)
  induction N with
  | zero => simp [FinRobust.feas_zero, system]
  | succ N ih =>
    rw [FinRobust.feas_succ, ih, cpre_enc (by omega)]
    congr 1
    split_ifs <;> omega

/-- Theorem 5.2: `N^r_S(C_k) = 2^k`; here `n = |Fin k × Bool| = 2k`, so `N^r_S = 2^{n/2}`. -/
theorem onset [NeZero k] :
    (system k).onset = 2 ^ k ∧ Fintype.card (Fin k × Bool) = 2 * k ∧
      (system k).onset = 2 ^ (Fintype.card (Fin k × Bool) / 2) := by
  have hpos := Nat.one_le_two_pow (n := k)
  have hcard : Fintype.card (Fin k × Bool) = 2 * k := by
    simp [Fintype.card_prod, mul_comm]
  have hR : (system k).RSF (2 ^ k) := (system k).rsf_of_subset (by
    rw [orbit, orbit, min_eq_left le_rfl, min_eq_right (by omega)])
  have hfail : ∀ (N : ℕ) [NeZero N], N < 2 ^ k → ¬ (system k).RSF N := by
    intro N hN0 hN h
    have hN1 := NeZero.ne N
    set c := N - 1 with hc
    have hlt : c + 1 < 2 ^ k := by omega
    have hnall : ¬ ∀ j : Fin k, c.testBit j = true := fun h' => (all_ones_iff (by omega)).1 h' hlt
    have hex : ∃ t, t < k ∧ c.testBit t = false := by
      by_contra hne
      push Not at hne
      exact hnall fun j => by simpa using hne j j.isLt
    classical
    let t := Nat.find hex
    have ht : t < k ∧ c.testBit t = false := Nat.find_spec hex
    have hlow : ∀ j < t, c.testBit j = true := fun j hj => by
      have h1 := Nat.find_min hex hj
      have hjk : j < k := by omega
      cases hb : c.testBit j
      · exact absurd ⟨hjk, hb⟩ h1
      · rfl
    have hS := h (⟨t, ht.1⟩, true) (insert (⟨t, ht.1⟩, false) (ps k (univ.filter (· < ⟨t, ht.1⟩))))
      (by show _ ∈ succSets k _; simp [succSets])
    have hsub : insert (⟨t, ht.1⟩, false) (ps k (univ.filter (· < ⟨t, ht.1⟩))) ⊆
        (system k).feas (N - 1) := by
      rw [orbit, min_eq_left (by omega), insert_subset_iff, mem_enc, ps_subset_enc]
      exact ⟨ht.2.symm, fun j hj => hlow j (by simpa using Fin.lt_def.1 (mem_filter.1 hj).2)⟩
    have hmem := hS hsub (mem_insert_self _ _)
    rw [orbit, min_eq_left (by omega), mem_enc] at hmem
    have hNc : N = c + 1 := by omega
    rw [hNc, testBit_succ_eq, ite_eq_left hlow] at hmem
    simp [ht.2] at hmem
  have honset : (system k).onset = 2 ^ k := by
    refine le_antisymm ?_ ((system k).le_onset fun N _ hN => ?_)
    · exact_mod_cast (system k).onset_le hR
    · by_contra hlt
      exact hfail N (by exact_mod_cast not_le.1 hlt) hN
  refine ⟨honset, hcard, ?_⟩
  rw [honset, hcard, Nat.mul_div_cancel_left _ (by norm_num)]

end Counter

end MPC
