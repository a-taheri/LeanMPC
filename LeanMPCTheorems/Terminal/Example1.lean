module

public import LeanMPCTheorems.Terminal.Reached
public import LeanMPCTheorems.Ladder.Onsets
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The system of Example 1

`X = U = ℝ`, `Z = { (x,u) : 0 ≤ u ≤ 1/4 }`, `f(x,u) = −(x² − u)²`, `ℓ(x,u) = u²`, `V_f ≡ 0`.
`P[S]` is `problem.withTerminal S`; the terminal set of `problem` itself is `Set.univ` and
plays no role. Example 1 is `P[[0,1]]`, stated with `U = ℝ` and the input constraint in `Z`,
which gives the same admissible transitions; its statements are proved in
`LeanMPCTheorems/EveryHorizon.lean`.

* `P[[0,1]]`: `reach_eq` (`R = (−∞,0]`), `feasible_eq` (`X_N = [−√q_N, √q_N]` for `N ≥ 1`).

The sequence `q_N` (`N ≥ 1`) is the function `q : ℕ → ℝ` with `q 0 = 0` and
`q (N+1) = 1/4 + √√(q N)`, so that `q 1 = 1/4` (`q_one`) and `q_{N+1} = 1/4 + q_N^{1/4}`.
-/

@[expose] public section

namespace MPC

namespace Example1

open Set Filter Topology

/-- The system of Example 1 (terminal set `Set.univ`; `P[S]` is `withTerminal S`). -/
noncomputable def problem : Problem ℝ ℝ where
  f x u := -(x ^ 2 - u) ^ 2
  Z := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 / 4}
  ℓ _ u := u ^ 2
  Vf _ := 0
  Xf := Set.univ

section Fields

variable (S : Set ℝ) (x u : ℝ)

@[simp] theorem mem_Z : (x, u) ∈ (problem.withTerminal S).Z ↔ 0 ≤ u ∧ u ≤ 1 / 4 := Iff.rfl

@[simp] theorem f_eq : (problem.withTerminal S).f x u = -(x ^ 2 - u) ^ 2 := rfl

@[simp] theorem ℓ_eq : (problem.withTerminal S).ℓ x u = u ^ 2 := rfl

@[simp] theorem Vf_eq : (problem.withTerminal S).Vf x = 0 := rfl

@[simp] theorem Xf_eq : (problem.withTerminal S).Xf = S := rfl

end Fields

/-! ### The sequence `q_N` -/

/-- `q 0 = 0` and `q (N+1) = 1/4 + √√(q N)`; so `q_1 = 1/4` and `q_{N+1} = 1/4 + q_N^{1/4}`. -/
noncomputable def q : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 / 4 + √(√(q n))

theorem q_zero : q 0 = 0 := rfl

theorem q_succ (n : ℕ) : q (n + 1) = 1 / 4 + √(√(q n)) := rfl

theorem q_one : q 1 = 1 / 4 := by
  rw [q_succ, q_zero, Real.sqrt_zero, Real.sqrt_zero, add_zero]

theorem q_nonneg : ∀ n, 0 ≤ q n
  | 0 => le_rfl
  | n + 1 => by rw [q_succ]; positivity

/-! ### Reach set and feasible sets -/

/-- Example 1: `R = (−∞,0]`, so for `S = [0,1]`, `S ∩ R = {0}`. -/
theorem reach_eq : problem.R = Iic 0 ∧ Icc 0 1 ∩ problem.R = {0} := by
  have hR : problem.R = Iic 0 := by
    ext y
    show (∃ x ∈ problem.reach 0, ∃ u, (x, u) ∈ problem.Z ∧ problem.f x u = y) ↔ y ≤ 0
    constructor
    · rintro ⟨x, -, u, -, rfl⟩
      show -(x ^ 2 - u) ^ 2 ≤ 0
      nlinarith [sq_nonneg (x ^ 2 - u)]
    · intro hy
      refine ⟨√(√(-y)), Set.mem_univ _, 0, ⟨le_rfl, by norm_num⟩, ?_⟩
      show -((√(√(-y))) ^ 2 - 0) ^ 2 = y
      rw [Real.sq_sqrt (Real.sqrt_nonneg _), sub_zero, Real.sq_sqrt (by linarith)]
      ring
  refine ⟨hR, ?_⟩
  rw [hR]
  ext y
  simp only [mem_inter_iff, mem_Icc, mem_Iic, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, -⟩, h1⟩
    linarith
  · rintro rfl
    norm_num

theorem fourth_le_iff {t r : ℝ} (hr : 0 ≤ r) : (t ^ 2) ^ 2 ≤ r ↔ |t| ≤ √(√r) := by
  rw [Real.le_sqrt (abs_nonneg t) (Real.sqrt_nonneg r), Real.le_sqrt (by positivity) hr, sq_abs]

theorem exists_input_iff {y r : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) :
    (∃ u : ℝ, (0 ≤ u ∧ u ≤ 1 / 4) ∧ |y - u| ≤ r) ↔ y ≤ 1 / 4 + r := by
  constructor
  · rintro ⟨u, ⟨-, hu⟩, h⟩
    have := (abs_le.1 h).2
    linarith
  · intro h
    rcases le_total y (1 / 4) with hy4 | hy4
    · exact ⟨y, ⟨hy, hy4⟩, by simp [hr]⟩
    · exact ⟨1 / 4, ⟨by norm_num, le_rfl⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- For `P[[0,1]]` and `N ≥ 1`: `x ∈ X_N ⇔ x² ≤ q_N`. -/
theorem mem_feasible_iff_sq (N : ℕ) (x : ℝ) :
    x ∈ (problem.withTerminal (Icc 0 1)).feasible (N + 1) ↔ x ^ 2 ≤ q (N + 1) := by
  induction N generalizing x with
  | zero =>
    rw [Problem.mem_feasible_succ_iff, q_one]
    simp only [Problem.mem_feasible_zero, mem_Z, f_eq, Xf_eq, mem_Icc]
    constructor
    · rintro ⟨u, ⟨-, hu1⟩, hf0, -⟩
      have h : (x ^ 2 - u) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      have := pow_eq_zero_iff two_ne_zero |>.1 h
      linarith
    · intro hx
      exact ⟨x ^ 2, ⟨sq_nonneg x, hx⟩, by norm_num, by norm_num⟩
  | succ N ih =>
    rw [Problem.mem_feasible_succ_iff, q_succ]
    simp only [mem_Z, f_eq, ih, neg_sq, fourth_le_iff (q_nonneg _)]
    exact exists_input_iff (sq_nonneg x) (Real.sqrt_nonneg _)

/-- For `P[[0,1]]` and every `N ≥ 1`, `X_N = [−√q_N, √q_N]`. -/
theorem feasible_eq : ∀ N : ℕ, 1 ≤ N →
    (problem.withTerminal (Icc 0 1)).feasible N = Icc (-√(q N)) (√(q N)) := by
  intro N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  ext x
  rw [mem_feasible_iff_sq, mem_Icc, Real.sq_le (q_nonneg _)]

/-! ### The terminal set `ℝ` -/

/-! ### A closed-loop sequence -/

end Example1

end MPC
