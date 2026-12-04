import LeanMPC.NonDeterministic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Stochastic systems with bounded disturbances: almost-sure guarantees

The system `x⁺ = f x u w` is driven by a disturbance process `w k : Ω → W` on a measure space
`(Ω, μ)`, and every disturbance lies in a set `S` (its support) almost surely. The measure is
arbitrary: no property of it is used, so it may be a probability measure. The controller plans for
every disturbance in `S`: its prediction model is the non-deterministic problem `toND` whose
successor sets are the images `f x u '' S`.

A countable intersection of almost-sure events is almost sure. Hence, outside one null set, the
sample paths of the closed loop are runs of the non-deterministic problem (`Run.ae_run`), and
every result of `NonDeterministic.lean` holds almost surely. No measurability or adaptedness is
assumed: the statements hold for every sample path, whatever the solver does, as long as it
meets the requirement `SolverOK` on each sample path.

Main results:
* `Run.ae_admissible`, `Run.ae_constraint`: almost surely, the plans are admissible and the
  constraints hold at all times,
* `Run.ae_tendsto_stage`, `Run.ae_tendsto_of_le_stage`: almost surely, the stage cost, and every
  nonnegative function of the state that it dominates, converges to zero,
* `Run.ae_sum_stage_le_slack`, `Run.ae_frequently_stage_le_slack`: for a disturbance that does not
  vanish at the origin, almost surely the accumulated stage cost over `T` steps is at most
  `c₀ + T δ`, and the stage cost is at most `δ + ε` at infinitely many times.

Expected costs are treated in `StochasticExpected.lean`.
-/

namespace LeanMPC

/-- Data of a model predictive controller for a system with a disturbance: `x⁺ = f x u w`,
where every disturbance lies in the set `S`. -/
structure StochProblem (X U W : Type*) where
  /-- dynamics, `x⁺ = f x u w` -/
  f : X → U → W → X
  /-- set in which every disturbance lies almost surely -/
  S : Set W
  /-- mixed constraints on state and input -/
  Z : Set (X × U)
  /-- terminal set -/
  Xf : Set X
  /-- stage cost -/
  ℓ : X → U → ℝ
  /-- terminal cost -/
  Vf : X → ℝ

namespace StochProblem

open MeasureTheory

variable {X U W : Type*}

/-- The non-deterministic problem whose successor sets are the images of the support. -/
def toND (P : StochProblem X U W) : NDProblem X U where
  F x u := P.f x u '' P.S
  Z := P.Z
  Xf := P.Xf
  ℓ := P.ℓ
  Vf := P.Vf

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A closed loop of the stochastic system. At time `k` the state is `x k ω`, the plan is
`π k ω :: r k ω` and the input `π k ω (x k ω)` is applied, in the sample `ω`. The disturbances
lie in `S` almost surely, and on every sample path the solver meets the requirement
`NDProblem.SolverOK` of the non-deterministic problem. -/
structure Run (P : StochProblem X U W) (κ : X → U) (μ : Measure Ω)
    (x : ℕ → Ω → X) (π : ℕ → Ω → X → U) (r : ℕ → Ω → List (X → U)) (w : ℕ → Ω → W) : Prop where
  noise : ∀ k, ∀ᵐ ω ∂μ, w k ω ∈ P.S
  step : ∀ k ω, x (k + 1) ω = P.f (x k ω) (π k ω (x k ω)) (w k ω)
  solver : ∀ ω, P.toND.SolverOK κ (fun k => x k ω) (fun k => π k ω) (fun k => r k ω)

variable {P : StochProblem X U W} {κ : X → U} {μ : Measure Ω}
  {x : ℕ → Ω → X} {π : ℕ → Ω → X → U} {r : ℕ → Ω → List (X → U)} {w : ℕ → Ω → W}

/-- Outside a null set, the sample paths of a closed loop are runs of the non-deterministic
problem. -/
theorem Run.ae_run (hrun : Run P κ μ x π r w) :
    ∀ᵐ ω ∂μ, P.toND.Run κ (fun k => x k ω) (fun k => π k ω) (fun k => r k ω) := by
  have h : ∀ᵐ ω ∂μ, ∀ k, w k ω ∈ P.S := ae_all_iff.2 hrun.noise
  filter_upwards [h] with ω hω
  refine ⟨fun k => ?_, hrun.solver ω⟩
  show x (k + 1) ω ∈ P.f (x k ω) (π k ω (x k ω)) '' P.S
  rw [hrun.step k ω]
  exact Set.mem_image_of_mem _ (hω k)

/-- Almost surely, the plan is admissible at every time. -/
theorem Run.ae_admissible (hκ : P.toND.TerminalSet κ) (hrun : Run P κ μ x π r w)
    (h0 : ∀ ω, P.toND.Admissible (x 0 ω) (π 0 ω :: r 0 ω)) :
    ∀ᵐ ω ∂μ, ∀ k, P.toND.Admissible (x k ω) (π k ω :: r k ω) := by
  filter_upwards [hrun.ae_run] with ω hω
  exact fun k => hω.admissible hκ (h0 ω) k

/-- Almost surely, the constraints hold at every time. -/
theorem Run.ae_constraint (hκ : P.toND.TerminalSet κ) (hrun : Run P κ μ x π r w)
    (h0 : ∀ ω, P.toND.Admissible (x 0 ω) (π 0 ω :: r 0 ω)) :
    ∀ᵐ ω ∂μ, ∀ k, (x k ω, π k ω (x k ω)) ∈ P.Z := by
  filter_upwards [hrun.ae_run] with ω hω
  exact fun k => hω.constraint hκ (h0 ω) k

/-- Almost surely, the stage cost converges to zero, for nonnegative costs, a nonempty support and
an initial plan of finite worst-case cost. -/
theorem Run.ae_tendsto_stage (hκ : P.toND.TerminalLaw κ) (hrun : Run P κ μ x π r w)
    (h0 : ∀ ω, P.toND.Admissible (x 0 ω) (π 0 ω :: r 0 ω)) {c₀ : Ω → ℝ}
    (hc₀ : ∀ ω, P.toND.CostLe (x 0 ω) (π 0 ω :: r 0 ω) (c₀ ω)) (hS : P.S.Nonempty)
    (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun k => P.ℓ (x k ω) (π k ω (x k ω))) Filter.atTop (nhds 0) := by
  filter_upwards [hrun.ae_run] with ω hω
  exact hω.tendsto_stage hκ (h0 ω) (hc₀ ω) (fun x u => hS.image _) hℓ hV

/-- Almost surely, every nonnegative function of the state that the stage cost dominates
converges to zero. -/
theorem Run.ae_tendsto_of_le_stage (hκ : P.toND.TerminalLaw κ) (hrun : Run P κ μ x π r w)
    (h0 : ∀ ω, P.toND.Admissible (x 0 ω) (π 0 ω :: r 0 ω)) {c₀ : Ω → ℝ}
    (hc₀ : ∀ ω, P.toND.CostLe (x 0 ω) (π 0 ω :: r 0 ω) (c₀ ω)) (hS : P.S.Nonempty)
    (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x)
    (σ : X → ℝ) (hσ0 : ∀ x, 0 ≤ σ x) (hσ : ∀ x u, σ x ≤ P.ℓ x u) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun k => σ (x k ω)) Filter.atTop (nhds 0) := by
  filter_upwards [hrun.ae_run] with ω hω
  exact hω.tendsto_of_le_stage hκ (h0 ω) (hc₀ ω) (fun x u => hS.image _) hℓ hV σ hσ0 hσ

/-- Almost surely, the accumulated stage cost over `T` steps is at most `c₀ + T δ`, for the
terminal conditions with slack `δ`. -/
theorem Run.ae_sum_stage_le_slack {δ : ℝ} (hκ : P.toND.PracticalTerminalLaw κ δ)
    (hrun : Run P κ μ x π r w) (h0 : ∀ ω, P.toND.Admissible (x 0 ω) (π 0 ω :: r 0 ω))
    {c₀ : Ω → ℝ} (hc₀ : ∀ ω, P.toND.CostLe (x 0 ω) (π 0 ω :: r 0 ω) (c₀ ω))
    (hS : P.S.Nonempty) (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x) :
    ∀ᵐ ω ∂μ, ∀ T : ℕ, ∑ k ∈ Finset.range T, P.ℓ (x k ω) (π k ω (x k ω)) ≤ c₀ ω + T * δ := by
  filter_upwards [hrun.ae_run] with ω hω
  exact fun T => hω.sum_stage_le_slack hκ (h0 ω) (hc₀ ω) (fun x u => hS.image _) hℓ hV T

/-- Almost surely, for every `ε > 0` the stage cost is at most `δ + ε` at infinitely many
times. -/
theorem Run.ae_frequently_stage_le_slack {δ : ℝ} (hκ : P.toND.PracticalTerminalLaw κ δ)
    (hrun : Run P κ μ x π r w) (h0 : ∀ ω, P.toND.Admissible (x 0 ω) (π 0 ω :: r 0 ω))
    {c₀ : Ω → ℝ} (hc₀ : ∀ ω, P.toND.CostLe (x 0 ω) (π 0 ω :: r 0 ω) (c₀ ω))
    (hS : P.S.Nonempty) (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε →
      ∃ᶠ k in Filter.atTop, P.ℓ (x k ω) (π k ω (x k ω)) ≤ δ + ε := by
  filter_upwards [hrun.ae_run] with ω hω
  exact fun ε hε =>
    hω.frequently_stage_le_slack hκ (h0 ω) (hc₀ ω) (fun x u => hS.image _) hℓ hV hε

/-- The hypotheses can be met: for a nonempty support, from every state and plan there is a closed
loop in which the disturbances lie in the support and the solver returns the shifted plan. -/
theorem exists_run (P : StochProblem X U W) (κ : X → U) (hS : P.S.Nonempty) (μ : Measure Ω)
    (x₀ : X) (π₀ : X → U) (r₀ : List (X → U)) :
    ∃ (x : ℕ → Ω → X) (π : ℕ → Ω → X → U) (r : ℕ → Ω → List (X → U)) (w : ℕ → Ω → W),
      (∀ ω, x 0 ω = x₀) ∧ Run P κ μ x π r w := by
  obtain ⟨x, π, r, hx0, -, -, hrun, -⟩ :=
    NDProblem.exists_run (P := P.toND) (fun x u => hS.image _) κ x₀ π₀ r₀
  have hw : ∀ k, ∃ w ∈ P.S, P.f (x k) (π k (x k)) w = x (k + 1) := fun k => hrun.step k
  choose w hwS hwx using hw
  refine ⟨fun k _ => x k, fun k _ => π k, fun k _ => r k, fun k _ => w k, fun _ => hx0,
    ?_, ?_, ?_⟩
  · intro k
    exact ae_of_all _ (fun _ => hwS k)
  · intro k ω
    exact (hwx k).symm
  · intro ω
    exact hrun.solver

end StochProblem

end LeanMPC
