import LeanMPC.Stochastic

/-!
# A scalar system with an additive disturbance

The system `x⁺ = x / 2 + u + w` has a disturbance `|w| ≤ 1` that does not vanish at the origin.
The constraints are `|x| ≤ 5` and `|u| ≤ 3`, the terminal set is `{x | |x| ≤ 2}`, the terminal
control law is `u = -x / 4`, under which the closed loop is `x⁺ = x / 4 + w`, and the costs are
`ℓ x u = x² + u²` and `Vf x = 2 x²`.

* The terminal conditions of `TerminalSet` hold (`terminalSet`). Hence every closed-loop sequence
  of the non-deterministic problem satisfies the constraints at all times (`closed_loop`), and,
  for a random disturbance with values in `[-1, 1]` almost surely, the constraints hold at all
  times almost surely (`ae_constraint`).
* The terminal cost decreases by the stage cost up to the slack `3` (`practicalLaw`). Hence
  along every closed-loop sequence the accumulated stage cost over `T` steps is at most
  `c₀ + 3 T` (`sum_stage_le`), and for every `ε > 0` the stage cost is at most `3 + ε` at
  infinitely many times (`frequently_stage_le`). The state does not converge to the origin, since
  the disturbance does not vanish there.
-/

open LeanMPC

noncomputable section

namespace LeanMPC.Examples.AdditiveDisturbance

/-- The system `x⁺ = x / 2 + u + w` with the disturbance in `[-1, 1]`. -/
def problem : StochProblem ℝ ℝ ℝ where
  f x u w := x / 2 + u + w
  S := Set.Icc (-1) 1
  Z := {p | |p.1| ≤ 5 ∧ |p.2| ≤ 3}
  Xf := {x | |x| ≤ 2}
  ℓ x u := x ^ 2 + u ^ 2
  Vf x := 2 * x ^ 2

/-- The terminal control law `u = -x / 4`. -/
def κ (x : ℝ) : ℝ := -x / 4

theorem support_nonempty : problem.S.Nonempty := Set.nonempty_Icc.2 (by norm_num)

theorem succ_nonempty (x u : ℝ) : (problem.toND.F x u).Nonempty := support_nonempty.image _

/-- On the terminal set, the terminal law satisfies the constraints and keeps the state in the
terminal set for every disturbance in `[-1, 1]`. -/
theorem terminalSet : problem.toND.TerminalSet κ where
  admissible x hx := by
    have hx' : |x| ≤ 2 := hx
    have h1 := abs_le.1 hx'
    show |x| ≤ 5 ∧ |κ x| ≤ 3
    refine ⟨by linarith, ?_⟩
    rw [abs_le]
    unfold κ
    constructor <;> linarith [h1.1, h1.2]
  invariant x hx y hy := by
    obtain ⟨w, hw, rfl⟩ := hy
    have h1 := abs_le.1 (show |x| ≤ 2 from hx)
    have h2 : -1 ≤ w ∧ w ≤ 1 := hw
    show |x / 2 + κ x + w| ≤ 2
    rw [abs_le]
    unfold κ
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- On the terminal set, for every disturbance in `[-1, 1]`, the terminal cost decreases by the
stage cost up to the slack `3`. -/
theorem practicalLaw : problem.toND.PracticalTerminalLaw κ 3 where
  toTerminalSet := terminalSet
  decrease x _ y hy := by
    obtain ⟨w, hw, rfl⟩ := hy
    have h2 : -1 ≤ w ∧ w ≤ 1 := hw
    have hw2 : w ^ 2 ≤ 1 := by nlinarith [h2.1, h2.2]
    show x ^ 2 + κ x ^ 2 + 2 * (x / 2 + κ x + w) ^ 2 ≤ 2 * x ^ 2 + 3
    unfold κ
    nlinarith [sq_nonneg (x - 8 * w / 13), hw2]

/-- Robust constraint satisfaction: for every closed-loop sequence with an admissible first plan,
the constraints hold at all times. -/
theorem closed_loop {x : ℕ → ℝ} {π : ℕ → ℝ → ℝ} {r : ℕ → List (ℝ → ℝ)}
    (hrun : problem.toND.Run κ x π r)
    (h0 : problem.toND.Admissible (x 0) (π 0 :: r 0)) :
    ∀ k, |x k| ≤ 5 ∧ |π k (x k)| ≤ 3 :=
  fun k => hrun.constraint terminalSet h0 k

/-- Along every closed-loop sequence whose first plan has the worst-case cost bound `c₀`, the
accumulated stage cost over `T` steps is at most `c₀ + 3 T`. -/
theorem sum_stage_le {x : ℕ → ℝ} {π : ℕ → ℝ → ℝ} {r : ℕ → List (ℝ → ℝ)}
    (hrun : problem.toND.Run κ x π r)
    (h0 : problem.toND.Admissible (x 0) (π 0 :: r 0)) {c₀ : ℝ}
    (hc₀ : problem.toND.CostLe (x 0) (π 0 :: r 0) c₀) (T : ℕ) :
    ∑ k ∈ Finset.range T, (x k ^ 2 + π k (x k) ^ 2) ≤ c₀ + T * 3 :=
  hrun.sum_stage_le_slack practicalLaw h0 hc₀ succ_nonempty
    (fun x u => by show 0 ≤ x ^ 2 + u ^ 2; positivity)
    (fun x => by show 0 ≤ 2 * x ^ 2; positivity) T

/-- Practical convergence: for every `ε > 0`, the stage cost is at most `3 + ε` at infinitely
many times. -/
theorem frequently_stage_le {x : ℕ → ℝ} {π : ℕ → ℝ → ℝ} {r : ℕ → List (ℝ → ℝ)}
    (hrun : problem.toND.Run κ x π r)
    (h0 : problem.toND.Admissible (x 0) (π 0 :: r 0)) {c₀ : ℝ}
    (hc₀ : problem.toND.CostLe (x 0) (π 0 :: r 0) c₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in Filter.atTop, x k ^ 2 + π k (x k) ^ 2 ≤ 3 + ε :=
  hrun.frequently_stage_le_slack practicalLaw h0 hc₀ succ_nonempty
    (fun x u => by show 0 ≤ x ^ 2 + u ^ 2; positivity)
    (fun x => by show 0 ≤ 2 * x ^ 2; positivity) hε

section Random

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {x : ℕ → Ω → ℝ} {π : ℕ → Ω → ℝ → ℝ} {r : ℕ → Ω → List (ℝ → ℝ)} {w : ℕ → Ω → ℝ}

/-- Almost-sure constraint satisfaction: if the disturbances lie in `[-1, 1]` almost surely, the
constraints hold at all times almost surely. -/
theorem ae_constraint (hrun : problem.Run κ μ x π r w)
    (h0 : ∀ ω, problem.toND.Admissible (x 0 ω) (π 0 ω :: r 0 ω)) :
    ∀ᵐ ω ∂μ, ∀ k, |x k ω| ≤ 5 ∧ |π k ω (x k ω)| ≤ 3 := by
  filter_upwards [hrun.ae_constraint terminalSet h0] with ω hω
  exact fun k => hω k

/-- Almost surely, the accumulated stage cost over `T` steps is at most `c₀ + 3 T`. -/
theorem ae_sum_stage_le (hrun : problem.Run κ μ x π r w)
    (h0 : ∀ ω, problem.toND.Admissible (x 0 ω) (π 0 ω :: r 0 ω)) {c₀ : Ω → ℝ}
    (hc₀ : ∀ ω, problem.toND.CostLe (x 0 ω) (π 0 ω :: r 0 ω) (c₀ ω)) :
    ∀ᵐ ω ∂μ, ∀ T : ℕ, ∑ k ∈ Finset.range T, (x k ω ^ 2 + π k ω (x k ω) ^ 2) ≤ c₀ ω + T * 3 := by
  filter_upwards [hrun.ae_run] with ω hω
  exact fun T => sum_stage_le hω (h0 ω) (hc₀ ω) T

end Random

end LeanMPC.Examples.AdditiveDisturbance
