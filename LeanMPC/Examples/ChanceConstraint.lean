import LeanMPC.ChanceConstraint
import LeanMPC.Examples.ScalarTube
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Chance constraints for a scalar system with a random disturbance

The system `x⁺ = x + u + w` has the constraints `x ≤ 5`, `u ≤ 3` and `-u ≤ 3`. The disturbance `w`
is random, independent in time, with mean `0` and variance at most `1 / 4`. Nothing else is assumed
about its law: it may be Gaussian, unbounded or discrete. The constraints are required to hold at
every time with probability at least `9 / 10`, `4 / 5` and `4 / 5`.

The tube controller (`LeanMPC.ChanceConstraint`) runs the deterministic controller of the design
`ScalarTube.design` on the nominal system, with the constraints tightened by `ρ = (2, 1, 1)`
(`x ≤ 3`, `u ≤ 2`, `-u ≤ 2`), and applies `u = v + K (x - z)` with `K = -3 / 5`. The terminal
ingredients of the tightened design are certified in `ScalarTube`.

* The error `e = x - z` follows `e⁺ = (2 / 5) e + w`. The bound `Θ = 3 / 10` satisfies the Lyapunov
  inequality `(2 / 5)² Θ + 1 / 4 ≤ Θ` (`lyap`).
* The tightening is large enough: `(G j)² Θ ≤ p j ρ j²` for the three rows, with `p = (1/10, 1/5,
  1/5)` (`prs`). Here `G = (1, -3/5, 3/5)`.
* Hence `P (x_k ≤ 5) ≥ 9 / 10`, `P (u_k ≤ 3) ≥ 4 / 5` and `P (-u_k ≤ 3) ≥ 4 / 5` for all `k`
  (`chance_constraint`, `chance_constraint_events`), for every closed-loop run of the nominal
  controller.
* The hypotheses are satisfiable, also by an unbounded disturbance, for which no robust guarantee
  exists: on some probability space there are independent Gaussian disturbances with mean `0` and
  variance `1 / 4` (`exists_noise`), the nominal trajectory that stays at the origin is a
  closed-loop run of the deterministic controller (`zero_run`), and the conclusion holds for the
  resulting loop `x⁺ = (2 / 5) x + w` (`gaussian_example`).
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace LeanMPC.Examples.ChanceConstraint

/-- The tightening of the three constraints. -/
def ρ : Fin 3 → ℝ := ![2, 1, 1]

/-- The allowed violation probabilities of the three constraints. -/
def p : Fin 3 → ℝ := ![1 / 10, 1 / 5, 1 / 5]

/-- The bound on the error covariance. -/
def Θ : Matrix (Fin 1) (Fin 1) ℝ := !![3 / 10]

/-- The bound on the variance of the disturbance. -/
def Ξ : Matrix (Fin 1) (Fin 1) ℝ := !![1 / 4]

/-- The design with the constraints `x ≤ 5`, `u ≤ 3`, `-u ≤ 3`: the constraints of
`ScalarTube.design` loosened by `ρ`. -/
def original : LQ 1 1 3 :=
  { ScalarTube.design with b := fun j => ScalarTube.design.b j + ρ j }

theorem tighten_original : original.tighten ρ = ScalarTube.design :=
  LQ.tighten_loosen _ ρ

theorem original_b : original.b = ![5, 3, 3] := by
  funext j
  fin_cases j <;> simp [original, ScalarTube.design, ρ] <;> norm_num

theorem posΘ : ∀ g, 0 ≤ quad Θ g := by
  intro g
  simp [quad, Θ, Matrix.mulVec, dotProduct]
  nlinarith [sq_nonneg (g 0)]

/-- The Lyapunov inequality for the error: `(2 / 5)² Θ + Ξ ≤ Θ`. -/
theorem lyap : ∀ g, quad Θ (original.AKᵀ *ᵥ g) + quad Ξ g ≤ quad Θ g := by
  intro g
  simp [quad, Θ, Ξ, original, ScalarTube.design, LQ.AK, Matrix.mulVec, dotProduct]
  nlinarith [sq_nonneg (g 0)]

theorem pos_ρ : ∀ j, 0 < ρ j := by
  intro j
  fin_cases j <;> simp [ρ]

/-- The tightening is large enough for the probabilities `p`. -/
theorem prs : ∀ j, quad Θ (original.G j) ≤ p j * ρ j ^ 2 := by
  intro j
  fin_cases j <;>
    simp [quad, Θ, p, ρ, original, ScalarTube.design, LQ.G, Matrix.mulVec, dotProduct] <;>
    norm_num

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {z v : ℕ → Fin 1 → ℝ} {x u w : ℕ → Ω → Fin 1 → ℝ}

/-- **Chance constraints for the scalar example.** Let the nominal trajectory `(z, v)` be a
closed-loop run of the deterministic controller of the tightened design, with an admissible initial
plan, let `x` be the system under the tube controller, and let the disturbance have independent
values, mean zero and variance at most `1 / 4`. Then, at every time `k`, the constraints `x ≤ 5`,
`u ≤ 3` and `-u ≤ 3` hold with probabilities at least `9 / 10`, `4 / 5` and `4 / 5`. -/
theorem chance_constraint (h : original.TubeLoop z v x u w) {ε : ℕ → ℝ}
    {r : ℕ → List (Fin 1 → ℝ)} (hrun : ScalarTube.design.problem.Run ScalarTube.design.κ ε z v r)
    (h0 : ScalarTube.design.problem.Admissible (z 0) (v 0 :: r 0)) (hn : NoiseBound μ Ξ w)
    (k : ℕ) (j : Fin 3) :
    1 - p j ≤ μ.real {ω | (original.C *ᵥ x k ω + original.E *ᵥ u k ω) j ≤ original.b j} := by
  have c : (original.tighten ρ).Certificate := by
    rw [tighten_original]
    exact ScalarTube.certificate
  rw [← tighten_original] at hrun h0
  exact LQ.chance_constraint_of_run h c hrun h0 posΘ lyap hn pos_ρ prs k j

/-- The same statement for the three constraints `x ≤ 5`, `u ≤ 3` and `-u ≤ 3`. -/
theorem chance_constraint_events (h : original.TubeLoop z v x u w) {ε : ℕ → ℝ}
    {r : ℕ → List (Fin 1 → ℝ)} (hrun : ScalarTube.design.problem.Run ScalarTube.design.κ ε z v r)
    (h0 : ScalarTube.design.problem.Admissible (z 0) (v 0 :: r 0)) (hn : NoiseBound μ Ξ w)
    (k : ℕ) :
    9 / 10 ≤ μ.real {ω | x k ω 0 ≤ 5} ∧ 4 / 5 ≤ μ.real {ω | u k ω 0 ≤ 3} ∧
      4 / 5 ≤ μ.real {ω | -u k ω 0 ≤ 3} := by
  have e0 : {ω | (original.C *ᵥ x k ω + original.E *ᵥ u k ω) 0 ≤ original.b 0} =
      {ω | x k ω 0 ≤ 5} := by
    ext ω
    simp [original, ScalarTube.design, ρ, dotProduct]
    norm_num
  have e1 : {ω | (original.C *ᵥ x k ω + original.E *ᵥ u k ω) 1 ≤ original.b 1} =
      {ω | u k ω 0 ≤ 3} := by
    ext ω
    simp [original, ScalarTube.design, ρ, dotProduct]
    norm_num
  have e2 : {ω | (original.C *ᵥ x k ω + original.E *ᵥ u k ω) 2 ≤ original.b 2} =
      {ω | -u k ω 0 ≤ 3} := by
    ext ω
    simp [original, ScalarTube.design, ρ, dotProduct]
    norm_num
  have h0' := chance_constraint h hrun h0 hn k 0
  have h1' := chance_constraint h hrun h0 hn k 1
  have h2' := chance_constraint h hrun h0 hn k 2
  rw [e0] at h0'
  rw [e1] at h1'
  rw [e2] at h2'
  have p0 : p 0 = 1 / 10 := by simp [p]
  have p1 : p 1 = 1 / 5 := by simp [p]
  have p2 : p 2 = 1 / 5 := by simp [p]
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith

section Existence

/-- The variance parameter of the Gaussian disturbance. -/
def σ2 : ℝ≥0 := 1 / 4

theorem coe_σ2 : (σ2 : ℝ) = 1 / 4 := by
  simp [σ2]

/-- **The hypotheses on the disturbance are satisfiable by an unbounded disturbance.** On some
probability space there are independent Gaussian disturbances with mean `0` and variance `1 / 4`
that satisfy `NoiseBound`. -/
theorem exists_noise :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (w : ℕ → Ω → Fin 1 → ℝ), NoiseBound μ Ξ w := by
  obtain ⟨Ω, mΩ, P, X, hXm, hlaw, hind, hP⟩ := exists_iid ℕ (gaussianReal 0 σ2)
  refine ⟨Ω, mΩ, P, hP, fun k ω _ => X k ω, ?_⟩
  have hdot : ∀ (g : Fin 1 → ℝ) k ω, g ⬝ᵥ (fun _ : Fin 1 => X k ω) = g 0 * X k ω := by
    intro g k ω
    simp [dotProduct]
  have hL2 : ∀ k, MemLp (X k) 2 P := fun k => (hlaw k).memLp (memLp_id_gaussianReal 2)
  have hmean : ∀ k, ∫ ω, X k ω ∂P = 0 := by
    intro k
    have h := (hlaw k).integral_eq
    rw [integral_id_gaussianReal] at h
    exact h
  have hsq : ∀ k, ∫ ω, (X k ω) ^ 2 ∂P = 1 / 4 := by
    intro k
    have h1 := (hlaw k).variance_eq
    rw [variance_id_gaussianReal, variance_eq_sub (hL2 k)] at h1
    have h2 : (∫ ω, X k ω ∂P) = 0 := hmean k
    simp only [Pi.pow_apply] at h1
    rw [h2] at h1
    rw [coe_σ2] at h1
    linarith
  refine ⟨fun k => Measurable.of_eval (fun _ => hXm k), ?_, ?_, ?_, ?_⟩
  · exact hind.comp (fun _ a _ => a) (fun _ => Measurable.of_eval (fun _ => measurable_id))
  · intro k g
    simp only [hdot]
    rw [integral_const_mul, hmean k, mul_zero]
  · intro k g
    simp only [hdot]
    exact (hL2 k).const_mul (g 0)
  · intro k g
    simp only [hdot]
    have : ∫ ω, (g 0 * X k ω) ^ 2 ∂P = g 0 ^ 2 * (1 / 4) := by
      simp only [mul_pow]
      rw [integral_const_mul, hsq k]
    rw [this]
    simp [quad, Ξ, Matrix.mulVec, dotProduct]
    nlinarith [sq_nonneg (g 0)]

/-- The nominal trajectory that stays at the origin with the input `0`, as a closed-loop run of the
deterministic controller of the tightened design. -/
theorem zero_run :
    ScalarTube.design.problem.Run ScalarTube.design.κ (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => []) ∧ ScalarTube.design.problem.Admissible 0 (0 :: []) := by
  have hf : ScalarTube.design.problem.f (0 : Fin 1 → ℝ) 0 = 0 := by
    simp [LQ.problem]
  have hκ : ScalarTube.design.κ (0 : Fin 1 → ℝ) = 0 := by
    simp [LQ.κ]
  have hsh : ScalarTube.design.problem.shift ScalarTube.design.κ (0 : Fin 1 → ℝ) 0 [] = [0] := by
    simp [Problem.shift, Problem.extend, hf, hκ]
  have hadm : ScalarTube.design.problem.Admissible 0 (0 :: []) := by
    simp [LQ.problem, ScalarTube.design, quad, Matrix.mulVec, dotProduct]
    refine ⟨fun j => ?_, by norm_num⟩
    fin_cases j <;> simp
  refine ⟨⟨fun k => hf.symm, fun k hs => ?_⟩, hadm⟩
  have h : ScalarTube.design.problem.shift ScalarTube.design.κ
      ((fun _ => (0 : Fin 1 → ℝ)) k) ((fun _ => (0 : Fin 1 → ℝ)) k) ((fun _ => []) k) = [0] := hsh
  exact ⟨hadm, by rw [h]; simp⟩

/-- The tube controller around the nominal trajectory `(z, v)`: the state. -/
def xs (z v : ℕ → Fin 1 → ℝ) (w : ℕ → Ω → Fin 1 → ℝ) : ℕ → Ω → Fin 1 → ℝ
  | 0 => fun _ => z 0
  | k + 1 => fun ω => original.A *ᵥ xs z v w k ω +
      original.B *ᵥ (v k + original.K *ᵥ (xs z v w k ω - z k)) + w k ω

/-- The tube controller around the nominal trajectory `(z, v)`: the input. -/
def us (z v : ℕ → Fin 1 → ℝ) (w : ℕ → Ω → Fin 1 → ℝ) (k : ℕ) (ω : Ω) : Fin 1 → ℝ :=
  v k + original.K *ᵥ (xs z v w k ω - z k)

omit [MeasurableSpace Ω] in
theorem tubeLoop (z v : ℕ → Fin 1 → ℝ) (w : ℕ → Ω → Fin 1 → ℝ) :
    original.TubeLoop z v (xs z v w) (us z v w) w :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **A concrete instance with an unbounded disturbance.** On some probability space the
disturbance is Gaussian with mean `0` and variance `1 / 4`, and independent in time. The nominal
trajectory stays at the origin, so that the tube controller is the feedback `u = -(3 / 5) x` and
`x⁺ = (2 / 5) x + w`. At every time, the constraints `x ≤ 5`, `u ≤ 3` and `-u ≤ 3` hold with
probabilities at least `9 / 10`, `4 / 5` and `4 / 5`. All the hypotheses of
`chance_constraint_events` hold. -/
theorem gaussian_example :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (w : ℕ → Ω → Fin 1 → ℝ), NoiseBound μ Ξ w ∧ ∀ k,
        9 / 10 ≤ μ.real {ω | xs (fun _ => 0) (fun _ => 0) w k ω 0 ≤ 5} ∧
        4 / 5 ≤ μ.real {ω | us (fun _ => 0) (fun _ => 0) w k ω 0 ≤ 3} ∧
        4 / 5 ≤ μ.real {ω | -us (fun _ => 0) (fun _ => 0) w k ω 0 ≤ 3} := by
  obtain ⟨Ω, mΩ, μ, hμ, w, hn⟩ := exists_noise
  refine ⟨Ω, mΩ, μ, hμ, w, hn, fun k => ?_⟩
  exact chance_constraint_events (tubeLoop _ _ w) zero_run.1 zero_run.2 hn k

end Existence

end LeanMPC.Examples.ChanceConstraint
