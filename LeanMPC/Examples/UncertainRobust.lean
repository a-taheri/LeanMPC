import LeanMPC.NonDeterministic
import LeanMPC.Stochastic
import LeanMPC.Examples.UncertainDoubleIntegrator

/-!
# The uncertain double integrator under a non-deterministic and a random plant

The plant `x⁺ = A x + B(c) u` of `UncertainDoubleIntegrator` has an input gain known up to ten
percent: `B(c) = c₀ B₀ + c₁ B₁` with a convex combination `c` of the two vertex plants. Here `c`
is chosen anew at every step.

* In the non-deterministic problem `ndProblem`, `c` is any point of the simplex. The terminal
  conditions of `UncertainDoubleIntegrator.terminalLaw_polytope`, which hold for every fixed
  plant of the polytope, are the terminal conditions `ndTerminalLaw` of this problem. Hence every
  closed-loop sequence satisfies the constraints at all times (`closed_loop`), and the state
  converges to the origin (`tendsto_zero`).
* In the stochastic problem `stochProblem`, `c` is a random variable with values in the simplex
  almost surely. Almost surely, the constraints hold at all times (`ae_constraint`) and the state
  converges to the origin (`ae_tendsto_zero`).

The design, the weights and the level of the terminal set are those of the generated example.
-/

open Matrix
open LeanMPC.Examples.UncertainDoubleIntegrator
  (design Av Bv certificate terminalLaw_polytope LS dS dS_nonneg factor_S)

noncomputable section

namespace LeanMPC.Examples.UncertainRobust

/-- The system with a random or arbitrary plant in the polytope: the weight `c` of the vertex
plants is the disturbance, and it lies in the simplex. -/
def stochProblem : StochProblem (Fin 2 → ℝ) (Fin 1 → ℝ) (Fin 2 → ℝ) where
  f x u c := (∑ i, c i • Av i) *ᵥ x + (∑ i, c i • Bv i) *ᵥ u
  S := {c | (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1}
  Z := design.problem.Z
  Xf := design.problem.Xf
  ℓ := design.problem.ℓ
  Vf := design.problem.Vf

/-- The non-deterministic problem: at every step the plant is any plant of the polytope. -/
def ndProblem : NDProblem (Fin 2 → ℝ) (Fin 1 → ℝ) := stochProblem.toND

theorem support_nonempty : stochProblem.S.Nonempty :=
  ⟨fun _ => 1 / 2, fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩

theorem succ_nonempty (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : (ndProblem.F x u).Nonempty :=
  support_nonempty.image _

/-- The terminal conditions hold for every plant of the polytope at once. -/
theorem ndTerminalLaw : ndProblem.TerminalLaw design.κ where
  admissible x hx := certificate.terminalLaw.admissible x hx
  invariant x hx y hy := by
    obtain ⟨c, ⟨hc, hsum⟩, rfl⟩ := hy
    exact (terminalLaw_polytope c hc hsum).invariant x hx
  decrease x hx y hy := by
    obtain ⟨c, ⟨hc, hsum⟩, rfl⟩ := hy
    exact (terminalLaw_polytope c hc hsum).decrease x hx

/-- Robust constraint satisfaction: for every closed-loop sequence of the non-deterministic
problem with an admissible first plan, the constraints hold at all times. -/
theorem closed_loop {x : ℕ → Fin 2 → ℝ}
    {π : ℕ → (Fin 2 → ℝ) → Fin 1 → ℝ} {r : ℕ → List ((Fin 2 → ℝ) → Fin 1 → ℝ)}
    (hrun : ndProblem.Run design.κ x π r)
    (h0 : ndProblem.Admissible (x 0) (π 0 :: r 0)) :
    ∀ k, (x k, π k (x k)) ∈ design.problem.Z :=
  fun k => hrun.constraint ndTerminalLaw.toTerminalSet h0 k

/-- The state converges to the origin along every closed-loop sequence of the non-deterministic
problem whose first plan has a finite worst-case cost. -/
theorem tendsto_zero {x : ℕ → Fin 2 → ℝ}
    {π : ℕ → (Fin 2 → ℝ) → Fin 1 → ℝ} {r : ℕ → List ((Fin 2 → ℝ) → Fin 1 → ℝ)}
    (hrun : ndProblem.Run design.κ x π r)
    (h0 : ndProblem.Admissible (x 0) (π 0 :: r 0)) {c₀ : ℝ}
    (hc₀ : ndProblem.CostLe (x 0) (π 0 :: r 0) c₀) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  rw [tendsto_pi_nhds]
  intro i
  have h1 : Filter.Tendsto (fun k => (x k i) ^ 2) Filter.atTop (nhds 0) :=
    hrun.tendsto_of_le_stage ndTerminalLaw h0 hc₀ succ_nonempty
      (fun y u => certificate.ℓ_nonneg y u) (fun y => certificate.Vf_nonneg y)
      (fun y => (y i) ^ 2) (fun y => sq_nonneg _)
      (fun y u => by
        have h2 := sq_le_dotProduct_self y i
        have h3 := le_quad_of_factor LS dS dS_nonneg factor_S y
        have h4 := certificate.posR u
        show (y i) ^ 2 ≤ quad design.Q y + quad design.R u
        linarith)
  have h5 : Filter.Tendsto (fun k => |x k i|) Filter.atTop (nhds 0) := by
    have h6 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h6
    refine h6.congr (fun k => ?_)
    show Real.sqrt ((x k i) ^ 2) = |x k i|
    exact Real.sqrt_sq_eq_abs _
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr h5

section Random

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {x : ℕ → Ω → Fin 2 → ℝ} {π : ℕ → Ω → (Fin 2 → ℝ) → Fin 1 → ℝ}
  {r : ℕ → Ω → List ((Fin 2 → ℝ) → Fin 1 → ℝ)} {w : ℕ → Ω → Fin 2 → ℝ}

/-- Almost-sure constraint satisfaction for a random plant: if the weights `w k` lie in the
simplex almost surely, the constraints hold at all times almost surely. -/
theorem ae_constraint (hrun : stochProblem.Run design.κ μ x π r w)
    (h0 : ∀ ω, ndProblem.Admissible (x 0 ω) (π 0 ω :: r 0 ω)) :
    ∀ᵐ ω ∂μ, ∀ k, (x k ω, π k ω (x k ω)) ∈ design.problem.Z :=
  hrun.ae_constraint ndTerminalLaw.toTerminalSet h0

/-- Almost-sure convergence for a random plant: if the first plans have a finite worst-case
cost, the state converges to the origin almost surely. -/
theorem ae_tendsto_zero (hrun : stochProblem.Run design.κ μ x π r w)
    (h0 : ∀ ω, ndProblem.Admissible (x 0 ω) (π 0 ω :: r 0 ω)) {c₀ : Ω → ℝ}
    (hc₀ : ∀ ω, ndProblem.CostLe (x 0 ω) (π 0 ω :: r 0 ω) (c₀ ω)) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun k => x k ω) Filter.atTop (nhds 0) := by
  filter_upwards [hrun.ae_run] with ω hω
  exact tendsto_zero hω (h0 ω) (hc₀ ω)

end Random

end LeanMPC.Examples.UncertainRobust
