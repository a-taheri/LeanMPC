module

public import LeanMPCTheorems.Robust.Finite

/-!
# Nominal systems: Theorems 5.4c, 5.5(a) and 5.5(b)

* Theorem 5.4c: `Nominal.Y_succ`, `Nominal.preR_sUnion`, `Nominal.rsf_iff`.
* Theorem 5.5(a): `Nominal.onset_le_two_pow`.
* Theorem 5.5(b): the Wielandt system `Wielandt.system n` and `Wielandt.onset`.

`R` is the set of states that occur in some successor set, and `Y_N = X_N ∩ R` (D5.1).

For the Wielandt system `W_n` (`n = k + 2`), `x ∈ X_N` iff `x = 0 ∧ N = 0` or
`N + x = n + a·n + b·(n−1)` for some `a, b ∈ ℕ` (`Wielandt.mem_feas`). The numerical semigroup
`⟨n, n−1⟩` contains every `y ≥ (n−1)(n−2)` but not `t·n + 1` for `t ≤ n − 3`; this gives
`N^r_S(W_n) = (n−1)² + 1`.
-/

@[expose] public section

namespace MPC

open Finset

namespace Nominal

variable {X : Type*} [Fintype X] [DecidableEq X] (P : FinRobust X)

/-- Theorem 5.4c: for nominal systems, `Y_{N+1} = Pre_R(Y_N)`. -/
theorem Y_succ (h : P.IsNominal) (N : ℕ) : P.Y (N + 1) = P.preR (P.Y N) := by
  ext x
  simp only [FinRobust.Y, FinRobust.preR, mem_inter, mem_filter, FinRobust.feas_succ,
    FinRobust.mem_cpre]
  constructor
  · rintro ⟨⟨S, hS, hSY⟩, hR⟩
    obtain ⟨y, rfl⟩ := h x S hS
    exact ⟨hR, y, hS, singleton_subset_iff.1 hSY,
      P.mem_R.2 ⟨x, {y}, hS, mem_singleton_self y⟩⟩
  · rintro ⟨hR, y, hy, hyY, -⟩
    exact ⟨⟨{y}, hy, singleton_subset_iff.2 hyY⟩, hR⟩

/-- Theorem 5.4c: `Pre_R` preserves arbitrary unions: if `Y = ⋃ 𝒴`, then
`Pre_R(Y) = ⋃_{Z ∈ 𝒴} Pre_R(Z)`. -/
theorem preR_sUnion (𝒴 : Set (Finset X)) (Y : Finset X)
    (hY : (Y : Set X) = ⋃ Z ∈ 𝒴, (Z : Set X)) :
    (P.preR Y : Set X) = ⋃ Z ∈ 𝒴, (P.preR Z : Set X) := by
  ext x
  have hY' : ∀ y, y ∈ Y ↔ ∃ Z ∈ 𝒴, y ∈ Z := fun y => by
    rw [← mem_coe, hY]
    simp
  simp only [mem_coe, FinRobust.preR, mem_filter, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hR, y, hy, hyY⟩
    obtain ⟨Z, hZ, hyZ⟩ := (hY' y).1 hyY
    exact ⟨Z, hZ, hR, y, hy, hyZ⟩
  · rintro ⟨Z, hZ, hR, y, hy, hyZ⟩
    exact ⟨hR, y, hy, (hY' y).2 ⟨Z, hZ, hyZ⟩⟩

/-- Theorem 5.4c: for nominal systems and `N ≥ 1`, `RSF_N ⇔ Y_{N−1} ⊆ Y_N`. -/
theorem rsf_iff (h : P.IsNominal) (N : ℕ) [NeZero N] : P.RSF N ↔ P.Y (N - 1) ⊆ P.Y N := by
  constructor
  · intro hR y hy
    rw [FinRobust.Y, mem_inter] at hy ⊢
    obtain ⟨x, S, hS, hyS⟩ := P.mem_R.1 hy.2
    obtain ⟨y', rfl⟩ := h x S hS
    rw [mem_singleton] at hyS
    subst hyS
    exact ⟨singleton_subset_iff.1 (hR x _ hS (singleton_subset_iff.2 hy.1)), hy.2⟩
  · intro hsub x S hS hSY
    obtain ⟨y, rfl⟩ := h x S hS
    have hyR : y ∈ P.R := P.mem_R.2 ⟨x, {y}, hS, mem_singleton_self y⟩
    have := hsub (mem_inter.2 ⟨singleton_subset_iff.1 hSY, hyR⟩)
    exact singleton_subset_iff.2 (mem_inter.1 this).1

/-- Theorem 5.5(a): for nominal systems, if `RSF_N` holds for some `N ≥ 1`, then
`N^r_S ≤ 2^m` with `m = |R|`. -/
theorem onset_le_two_pow (h : P.IsNominal) (hex : ∃ (N : ℕ) (_ : NeZero N), P.RSF N) :
    P.onset ≤ 2 ^ P.R.card := by
  obtain ⟨K, hK⟩ := (P.rsf_iff_eventuallyConst).1 hex
  have hYit : ∀ N, P.Y N = P.preR^[N] (P.Y 0) := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih => rw [Y_succ P h, ih, Function.iterate_succ_apply']
  have hev : ∃ K, ∀ N, K ≤ N → P.preR^[N] (P.Y 0) = P.preR^[K] (P.Y 0) :=
    ⟨K, fun N hN => by rw [← hYit, ← hYit, FinRobust.Y, FinRobust.Y, hK N hN]⟩
  obtain ⟨i, hi, heq⟩ := exists_iterate_eq_iterate_succ P.preR (P.Y 0) P.R.powerset
    (fun N => by rw [← hYit, mem_powerset]; exact inter_subset_right) hev
  rw [card_powerset] at hi
  have hR : P.RSF (i + 1) := by
    rw [rsf_iff P h, Nat.add_sub_cancel, hYit i, hYit (i + 1), heq]
  refine (P.onset_le hR).trans ?_
  exact_mod_cast hi

end Nominal

/-! ### The Wielandt system (Theorem 5.5(b)) -/

namespace Wielandt

/-- Theorem 5.5(b): the Wielandt system `W_n` (`n ≥ 2`): `X = Fin n`, `succ(i) = { {i+1} }` for
`i ≤ n − 2`, `succ(n−1) = { {0}, {1} }`, and `X_f = {0}`. -/
def system (n : ℕ) (hn : 2 ≤ n) : FinRobust (Fin n) where
  succ i := if h : i.val + 1 < n then {{⟨i.val + 1, h⟩}} else {{⟨0, by omega⟩}, {⟨1, by omega⟩}}
  ne i S hS := by
    split at hS
    · rw [mem_singleton] at hS
      rw [hS]
      exact singleton_nonempty _
    · rw [mem_insert, mem_singleton] at hS
      rcases hS with rfl | rfl <;> exact singleton_nonempty _
  Xf := {⟨0, by omega⟩}

/-- The numerical semigroup `⟨k+2, k+1⟩` contains every `y ≥ k(k+1)`. -/
theorem mem_semigroup_of_ge (k y : ℕ) (hy : k * (k + 1) ≤ y) :
    ∃ a b, y = a * (k + 2) + b * (k + 1) := by
  have hdm := Nat.div_add_mod y (k + 1)
  have hr := Nat.mod_lt y (show 0 < k + 1 by omega)
  have ht : k ≤ y / (k + 1) := (Nat.le_div_iff_mul_le (show 0 < k + 1 by omega)).2 hy
  obtain ⟨d, hd⟩ : ∃ d, y / (k + 1) = y % (k + 1) + d := ⟨y / (k + 1) - y % (k + 1), by omega⟩
  refine ⟨y % (k + 1), d, ?_⟩
  rw [hd] at hdm
  nlinarith [hdm]

/-- `t(k+2) + 1 ∉ ⟨k+2, k+1⟩` for `t + 1 ≤ k`. -/
theorem not_mem_semigroup (k t : ℕ) (ht : t + 1 ≤ k) :
    ¬ ∃ a b, t * (k + 2) + 1 = a * (k + 2) + b * (k + 1) := by
  rintro ⟨a, b, h⟩
  rcases le_or_gt (a + b) t with hs | hs
  · have := Nat.mul_le_mul_right (k + 2) hs
    nlinarith
  · have := Nat.mul_le_mul_right (k + 1) (show t + 1 ≤ a + b by omega)
    nlinarith

theorem mem_cpre {k : ℕ} (h : 2 ≤ k + 2) {Z : Finset (Fin (k + 2))} {x : Fin (k + 2)} :
    x ∈ (system (k + 2) h).cpre Z ↔
      (∃ hx : x.val + 1 < k + 2, (⟨x.val + 1, hx⟩ : Fin (k + 2)) ∈ Z) ∨
        (x.val = k + 1 ∧ ((⟨0, by omega⟩ : Fin (k + 2)) ∈ Z ∨ (⟨1, by omega⟩ : Fin (k + 2)) ∈ Z)) := by
  rw [FinRobust.mem_cpre]
  show (∃ S ∈ (if h : x.val + 1 < k + 2 then _ else _), S ⊆ Z) ↔ _
  by_cases hx : x.val + 1 < k + 2
  · rw [dite_eq_left hx]
    simp only [mem_singleton, exists_eq_left, singleton_subset_iff]
    constructor
    · intro h'
      exact Or.inl ⟨hx, h'⟩
    · rintro (⟨_, h'⟩ | ⟨h', -⟩)
      · exact h'
      · omega
  · rw [dite_eq_right hx]
    simp only [mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left,
      singleton_subset_iff]
    constructor
    · intro h'
      exact Or.inr ⟨by omega, h'⟩
    · rintro (⟨h', -⟩ | ⟨-, h'⟩)
      · exact absurd h' hx
      · exact h'

/-- For `W_{k+2}`: `x ∈ X_N ⇔ (x = 0 ∧ N = 0) ∨ ∃ a b, N + x = n + a·n + b·(n−1)`. -/
theorem mem_feas (k : ℕ) (h : 2 ≤ k + 2) (N : ℕ) (x : Fin (k + 2)) :
    x ∈ (system (k + 2) h).feas N ↔
      (x.val = 0 ∧ N = 0) ∨ ∃ a b, N + x.val = (k + 2) + a * (k + 2) + b * (k + 1) := by
  induction N generalizing x with
  | zero =>
    rw [FinRobust.feas_zero]
    show x ∈ ({⟨0, by omega⟩} : Finset (Fin (k + 2))) ↔ _
    rw [mem_singleton, Fin.ext_iff]
    constructor
    · intro hx
      exact Or.inl ⟨hx, rfl⟩
    · rintro (⟨hx, -⟩ | ⟨a, b, hab⟩)
      · exact hx
      · have := x.isLt
        nlinarith
  | succ N ih =>
    rw [FinRobust.feas_succ, mem_cpre]
    by_cases hx : x.val + 1 < k + 2
    · have hiff := ih ⟨x.val + 1, hx⟩
      dsimp only at hiff
      constructor
      · rintro (⟨_, h'⟩ | ⟨h', -⟩)
        · rcases hiff.1 h' with ⟨h0, -⟩ | ⟨a, b, hab⟩
          · omega
          · exact Or.inr ⟨a, b, by omega⟩
        · omega
      · rintro (⟨-, h0⟩ | ⟨a, b, hab⟩)
        · omega
        · exact Or.inl ⟨hx, hiff.2 (Or.inr ⟨a, b, by omega⟩)⟩
    · have hxk : x.val = k + 1 := by have := x.isLt; omega
      have h0 := ih ⟨0, by omega⟩
      have h1 := ih ⟨1, by omega⟩
      dsimp only at h0 h1
      rw [h0, h1]
      constructor
      · rintro (⟨h', -⟩ | ⟨-, (⟨-, rfl⟩ | ⟨a, b, hab⟩) | (⟨h', -⟩ | ⟨a, b, hab⟩)⟩)
        · exact absurd h' hx
        · exact Or.inr ⟨0, 0, by omega⟩
        · exact Or.inr ⟨a + 1, b, by rw [hxk]; nlinarith [hab]⟩
        · omega
        · exact Or.inr ⟨a, b + 1, by rw [hxk]; nlinarith [hab]⟩
      · rintro (⟨h', -⟩ | ⟨a, b, hab⟩)
        · omega
        · refine Or.inr ⟨hxk, ?_⟩
          rw [hxk] at hab
          rcases a with _ | a
          · rcases b with _ | b
            · exact Or.inl (Or.inl ⟨rfl, by omega⟩)
            · exact Or.inr (Or.inr ⟨0, b, by nlinarith [hab]⟩)
          · exact Or.inl (Or.inr ⟨a, b, by nlinarith [hab]⟩)

/-- Every state is a successor (`R = X`): `{y} ∈ succ(x)` for some `x`. -/
theorem exists_pred (k : ℕ) (h : 2 ≤ k + 2) (y : Fin (k + 2)) :
    ∃ x, {y} ∈ (system (k + 2) h).succ x := by
  by_cases hy : y.val = 0
  · refine ⟨⟨k + 1, by omega⟩, ?_⟩
    show {y} ∈ (if h : k + 1 + 1 < k + 2 then _ else _)
    rw [dite_eq_right (by omega)]
    rw [show y = ⟨0, by omega⟩ from Fin.ext hy]
    exact mem_insert_self _ _
  · refine ⟨⟨y.val - 1, by omega⟩, ?_⟩
    show {y} ∈ (if h : y.val - 1 + 1 < k + 2 then _ else _)
    rw [dite_eq_left (by omega), mem_singleton]
    congr 1
    exact Fin.ext (by simp only; omega)

/-- If some `y ∈ X_{N−1}` is not in `X_N`, then `RSF_N` fails. -/
theorem not_rsf (k : ℕ) (h : 2 ≤ k + 2) (N : ℕ) [NeZero N] (y : Fin (k + 2))
    (h1 : y ∈ (system (k + 2) h).feas (N - 1)) (h2 : y ∉ (system (k + 2) h).feas N) :
    ¬ (system (k + 2) h).RSF N := by
  intro hR
  obtain ⟨x, hx⟩ := exists_pred k h y
  exact h2 (singleton_subset_iff.1 (hR x {y} hx (singleton_subset_iff.2 h1)))

/-- Theorem 5.5(b): `N^r_S(W_n) = (n−1)² + 1` for `n ≥ 2`. -/
theorem onset (n : ℕ) (hn : 2 ≤ n) : (system n hn).onset = ((n - 1) ^ 2 + 1 : ℕ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega]
  have hsq : (k + 1) ^ 2 = k * k + 2 * k + 1 := by ring
  -- `RSF` at `N₀ = (k+1)² + 1`: `X_{N₀} = X`.
  have hall : ∀ N, (k + 1) ^ 2 + 1 ≤ N → ∀ x, x ∈ (system (k + 2) hn).feas N := by
    intro N hN x
    rw [mem_feas]
    obtain ⟨a, b, hab⟩ := mem_semigroup_of_ge k (N + x.val - (k + 2)) (by
      have : k * (k + 1) = k * k + k := by ring
      omega)
    exact Or.inr ⟨a, b, by omega⟩
  have hR : (system (k + 2) hn).RSF ((k + 1) ^ 2 + 1) :=
    fun x S _ _ y _ => hall _ le_rfl y
  -- failures for `1 ≤ N ≤ (k+1)²`
  have hfail : ∀ (N : ℕ) [NeZero N], N ≤ (k + 1) ^ 2 → ¬ (system (k + 2) hn).RSF N := by
    intro N _ hN
    have hN0 := NeZero.ne N
    by_cases hN1 : N = 1
    · subst hN1
      refine not_rsf k hn 1 ⟨0, by omega⟩ ?_ ?_
      · rw [mem_feas]
        exact Or.inl ⟨rfl, rfl⟩
      · rw [mem_feas]
        rintro (⟨-, h'⟩ | ⟨a, b, hab⟩)
        · omega
        · simp only at hab
          nlinarith
    · have hdm := Nat.div_add_mod (N - 2) (k + 2)
      have hr := Nat.mod_lt (N - 2) (show 0 < k + 2 by omega)
      set q := (N - 2) / (k + 2) with hq
      set r := (N - 2) % (k + 2) with hrdef
      have hqk : q + 1 ≤ k := by
        by_contra hqk
        have : k * (k + 2) ≤ q * (k + 2) := Nat.mul_le_mul_right _ (by omega)
        have hm : (k + 2) * q = q * (k + 2) := Nat.mul_comm _ _
        have hkk : k * (k + 2) = k * k + 2 * k := by ring
        omega
      refine not_rsf k hn N ⟨k + 1 - r, by omega⟩ ?_ ?_
      · rw [mem_feas]
        refine Or.inr ⟨q, 0, ?_⟩
        simp only
        have hm : (k + 2) * q = q * (k + 2) := Nat.mul_comm _ _
        omega
      · rw [mem_feas]
        rintro (⟨-, h'⟩ | ⟨a, b, hab⟩)
        · omega
        · simp only at hab
          refine not_mem_semigroup k q hqk ⟨a, b, ?_⟩
          have hm : (k + 2) * q = q * (k + 2) := Nat.mul_comm _ _
          omega
  refine le_antisymm (by exact_mod_cast (system (k + 2) hn).onset_le hR)
    ((system (k + 2) hn).le_onset fun N _ hN => ?_)
  by_contra hlt
  exact hfail N (by exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast not_le.1 hlt)) hN

end Wielandt

end MPC
