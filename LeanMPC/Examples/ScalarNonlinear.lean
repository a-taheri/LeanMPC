import LeanMPC.ClosedLoop
import Mathlib.Analysis.Real.Sqrt

/-!
# A scalar nonlinear design

The system `x⁺ = x + x²/2 + u` with the constraints `|x| ≤ 2` and `|u| ≤ 1`, the stage cost
`x² + u²`, the terminal cost `3 x²`, the terminal set `{x | |x| ≤ 1}` and the terminal control
law `κ x = -x/2 - x²/2`, under which `x⁺ = x/2`.

The file shows the use of the library for a nonlinear system: the three terminal conditions are
polynomial inequalities on an interval, and `terminalLaw` proves them. Every result of
`LeanMPC.ClosedLoop` then applies.
-/

namespace LeanMPC.Examples.ScalarNonlinear

/-- The design. -/
noncomputable def problem : Problem ℝ ℝ where
  f x u := x + x ^ 2 / 2 + u
  Z := {p | |p.1| ≤ 2 ∧ |p.2| ≤ 1}
  Xf := {x | |x| ≤ 1}
  ℓ x u := x ^ 2 + u ^ 2
  Vf x := 3 * x ^ 2

/-- The terminal control law. -/
noncomputable def κ (x : ℝ) : ℝ := -x / 2 - x ^ 2 / 2

theorem f_κ (x : ℝ) : problem.f x (κ x) = x / 2 := by
  show x + x ^ 2 / 2 + κ x = x / 2
  unfold κ
  ring

/-- The terminal conditions hold. -/
theorem terminalLaw : problem.TerminalLaw κ where
  admissible := by
    intro x hx
    have hx' : |x| ≤ 1 := hx
    rw [abs_le] at hx'
    obtain ⟨h1, h2⟩ := hx'
    show |x| ≤ 2 ∧ |κ x| ≤ 1
    refine ⟨?_, ?_⟩
    · rw [abs_le]
      constructor <;> linarith
    · unfold κ
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x + 1), sq_nonneg (x - 1)]
  invariant := by
    intro x hx
    have hx' : |x| ≤ 1 := hx
    rw [abs_le] at hx'
    obtain ⟨h1, h2⟩ := hx'
    show |problem.f x (κ x)| ≤ 1
    rw [f_κ, abs_le]
    constructor <;> linarith
  decrease := by
    intro x hx
    have hx' : |x| ≤ 1 := hx
    rw [abs_le] at hx'
    obtain ⟨h1, h2⟩ := hx'
    show x ^ 2 + (κ x) ^ 2 + 3 * (problem.f x (κ x)) ^ 2 ≤ 3 * x ^ 2
    rw [f_κ]
    unfold κ
    have h : 0 ≤ 4 - 2 * x - x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℝ) ≤ 3 + x)]
    nlinarith [mul_nonneg (sq_nonneg x) h]

theorem ℓ_nonneg (x u : ℝ) : 0 ≤ problem.ℓ x u := add_nonneg (sq_nonneg x) (sq_nonneg u)

theorem Vf_nonneg (x : ℝ) : 0 ≤ problem.Vf x := mul_nonneg (by norm_num) (sq_nonneg x)

/-- Closed-loop guarantees for every run of the design: the constraints hold at all times, and
the state converges to the origin if the tolerances of the solver are nonnegative and
summable. -/
theorem closed_loop {ε : ℕ → ℝ} {x a : ℕ → ℝ} {r : ℕ → List ℝ}
    (hrun : problem.Run κ ε x a r) (h0 : problem.Admissible (x 0) (a 0 :: r 0))
    (hε0 : ∀ k, 0 ≤ ε k) (hε : Summable ε) :
    (∀ k, |x k| ≤ 2 ∧ |a k| ≤ 1) ∧ Filter.Tendsto x Filter.atTop (nhds 0) := by
  refine ⟨fun k => hrun.constraint terminalLaw h0 k, ?_⟩
  have h1 : Filter.Tendsto (fun k => (x k) ^ 2) Filter.atTop (nhds 0) :=
    hrun.tendsto_of_le_stage terminalLaw h0 ℓ_nonneg Vf_nonneg hε0 hε (fun y => y ^ 2)
      (fun y => sq_nonneg y) (fun y u => le_add_of_nonneg_right (sq_nonneg u))
  have h2 : Filter.Tendsto (fun k => |x k|) Filter.atTop (nhds 0) := by
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h1
    simp only [Real.sqrt_zero] at h3
    refine h3.congr (fun k => ?_)
    show Real.sqrt ((x k) ^ 2) = |x k|
    rw [Real.sqrt_sq_eq_abs]
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr h2

end LeanMPC.Examples.ScalarNonlinear
