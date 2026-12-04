import LeanMPC.Chain
import LeanMPC.Stochastic

/-!
# Stochastic MPC: the expected cost

The system `x⁺ = f x u w` is driven by a disturbance process `w k : Ω → W` whose terms have the law
`ν` and are independent of the past. The controller plans feedback laws and the cost of a plan is
its expectation. The costs are nonnegative and the integrals are in `ℝ≥0∞`, so no integrability
assumption is needed.

* `expCost P ν x πs`: the expected cost of the plan `πs` from `x`: for the empty plan the terminal
  cost, for `π :: πs` the stage cost plus the expectation of the cost of `πs` at the next state.
* `ExpTerminalLaw P ν κ δ`: the terminal conditions in expectation. The terminal law `κ` satisfies
  the constraints and keeps the state in the terminal set for every disturbance in the support `S`
  (`NDProblem.TerminalSet`), and the terminal cost decreases by the stage cost up to the slack `δ`
  in expectation: `ℓ x (κ x) + E Vf (f x (κ x) w) ≤ Vf x + δ`. The slack is needed for a
  disturbance that does not vanish at the origin, for instance `δ = tr (P Σ)` for a linear system
  with a quadratic terminal cost `Vf x = xᵀ P x` and a disturbance of covariance `Σ`.
* `expCost_append_le`: appending the terminal law to an admissible plan increases its expected cost
  by at most `δ`. This is the expected-cost counterpart of `NDProblem.costLe_append_slack`.
* `ExpRun`: a closed loop. The solver returns, whenever the shifted plan is admissible, an
  admissible plan whose expected cost is at most that of the shifted plan.
* `ExpRun.ae_admissible`: almost surely, the plan is admissible at all times.
* `ExpRun.sum_stage_le`: for every `T`, the expected accumulated stage cost satisfies
  `∑_{k < T} E ℓ (x k) (π k (x k)) ≤ E (expected cost of the initial plan) + T δ`.
* `ExpRun.ae_tendsto_stage`: for `δ = 0` and a finite expected cost of the initial plan, the stage
  cost converges to zero almost surely.

The plan chosen at time `k` must not anticipate the disturbance `w k`. This is expressed through
an information state `y k ω` of the controller, from which the state, the first law and the rest of
the plan are read off (`ex`, `ep`, `er`): `y k` is independent of `w k` (`hind`). It is so when the
disturbances are independent of each other and of the initial state, and `y k` depends only on the
initial state and on the disturbances up to time `k - 1` (`Chain.indepFun_of_adapted`). For a solver
without memory, `y k = x k`; for a warm-started solver, `y k` is the pair of the state and the plan,
with a σ-algebra of the user's choice. The measurability assumptions concern the stage cost and the
expected cost of the shifted plan as functions of `y`.
-/

namespace LeanMPC

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace StochProblem

variable {X U W : Type*} [MeasurableSpace W]

/-- The expected cost of a plan of feedback laws from `x`. For the empty plan it is the terminal
cost. For `π :: πs` it is the stage cost plus the expectation, over the disturbance with law `ν`,
of the expected cost of `πs` at the next state. -/
noncomputable def expCost (P : StochProblem X U W) (ν : Measure W) :
    X → List (X → U) → ℝ≥0∞
  | x, [] => ENNReal.ofReal (P.Vf x)
  | x, π :: πs => ENNReal.ofReal (P.ℓ x (π x)) + ∫⁻ w, expCost P ν (P.f x (π x) w) πs ∂ν

/-- Terminal conditions in expectation, with the slack `δ`. -/
structure ExpTerminalLaw (P : StochProblem X U W) (ν : Measure W) (κ : X → U) (δ : ℝ≥0∞) :
    Prop extends NDProblem.TerminalSet P.toND κ where
  /-- on the terminal set, the terminal cost decreases by the stage cost up to `δ` in expectation -/
  decrease : ∀ x ∈ P.Xf, ENNReal.ofReal (P.ℓ x (κ x)) +
    ∫⁻ w, ENNReal.ofReal (P.Vf (P.f x (κ x) w)) ∂ν ≤ ENNReal.ofReal (P.Vf x) + δ

variable {P : StochProblem X U W} {ν : Measure W} {κ : X → U} {δ : ℝ≥0∞}

/-- Appending the terminal law to an admissible plan increases its expected cost by at most `δ`. -/
theorem expCost_append_le [IsProbabilityMeasure ν] (hν : ∀ᵐ b ∂ν, b ∈ P.S)
    (hκ : P.ExpTerminalLaw ν κ δ) :
    ∀ (πs : List (X → U)) (x : X), P.toND.Admissible x πs →
      P.expCost ν x (πs ++ [κ]) ≤ P.expCost ν x πs + δ := by
  intro πs
  induction πs with
  | nil =>
    intro x hx
    exact hκ.decrease x hx
  | cons π πs ih =>
    intro x hx
    obtain ⟨-, h2⟩ := hx
    have h1 : ∫⁻ b, P.expCost ν (P.f x (π x) b) (πs ++ [κ]) ∂ν ≤
        ∫⁻ b, (P.expCost ν (P.f x (π x) b) πs + δ) ∂ν :=
      lintegral_mono_ae (hν.mono fun b hb => ih _ (h2 _ (Set.mem_image_of_mem _ hb)))
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one] at h1
    show ENNReal.ofReal (P.ℓ x (π x)) + ∫⁻ b, P.expCost ν (P.f x (π x) b) (πs ++ [κ]) ∂ν ≤
      (ENNReal.ofReal (P.ℓ x (π x)) + ∫⁻ b, P.expCost ν (P.f x (π x) b) πs ∂ν) + δ
    calc ENNReal.ofReal (P.ℓ x (π x)) + ∫⁻ b, P.expCost ν (P.f x (π x) b) (πs ++ [κ]) ∂ν
        ≤ ENNReal.ofReal (P.ℓ x (π x)) + (∫⁻ b, P.expCost ν (P.f x (π x) b) πs ∂ν + δ) :=
          add_le_add le_rfl h1
      _ = (ENNReal.ofReal (P.ℓ x (π x)) + ∫⁻ b, P.expCost ν (P.f x (π x) b) πs ∂ν) + δ :=
          (add_assoc _ _ _).symm

/-- The requirement on the solver: whenever the shifted plan, the remaining laws followed by the
terminal law, is admissible at the new state, the new plan is admissible and its expected cost is at
most that of the shifted plan. -/
def ExpSolverOK (P : StochProblem X U W) (ν : Measure W) (κ : X → U) (x : ℕ → X)
    (π : ℕ → X → U) (r : ℕ → List (X → U)) : Prop :=
  ∀ k, P.toND.Admissible (x (k + 1)) (r k ++ [κ]) →
    P.toND.Admissible (x (k + 1)) (π (k + 1) :: r (k + 1)) ∧
      P.expCost ν (x (k + 1)) (π (k + 1) :: r (k + 1)) ≤ P.expCost ν (x (k + 1)) (r k ++ [κ])

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A closed loop of the stochastic system. At time `k` the state is `x k ω`, the plan is
`π k ω :: r k ω` and the input `π k ω (x k ω)` is applied, in the sample `ω`. The disturbances lie
in `S` almost surely, and on every sample path the solver meets `ExpSolverOK`. -/
structure ExpRun (P : StochProblem X U W) (ν : Measure W) (κ : X → U) (μ : Measure Ω)
    (x : ℕ → Ω → X) (π : ℕ → Ω → X → U) (r : ℕ → Ω → List (X → U)) (w : ℕ → Ω → W) :
    Prop where
  noise : ∀ k, ∀ᵐ ω ∂μ, w k ω ∈ P.S
  step : ∀ k ω, x (k + 1) ω = P.f (x k ω) (π k ω (x k ω)) (w k ω)
  solver : ∀ ω, P.ExpSolverOK ν κ (fun k => x k ω) (fun k => π k ω) (fun k => r k ω)

variable {μ : Measure Ω} {x : ℕ → Ω → X} {π : ℕ → Ω → X → U} {r : ℕ → Ω → List (X → U)}
  {w : ℕ → Ω → W}

/-- Almost surely, the plan is admissible at every time. -/
theorem ExpRun.ae_admissible (hκ : P.toND.TerminalSet κ) (hrun : P.ExpRun ν κ μ x π r w)
    (h0 : ∀ ω, P.toND.Admissible (x 0 ω) (π 0 ω :: r 0 ω)) :
    ∀ᵐ ω ∂μ, ∀ k, P.toND.Admissible (x k ω) (π k ω :: r k ω) := by
  have h : ∀ᵐ ω ∂μ, ∀ k, w k ω ∈ P.S := ae_all_iff.2 hrun.noise
  filter_upwards [h] with ω hω
  intro k
  induction k with
  | zero => exact h0 ω
  | succ k ih =>
    have hy : x (k + 1) ω ∈ P.toND.F (x k ω) (π k ω (x k ω)) := by
      show x (k + 1) ω ∈ P.f (x k ω) (π k ω (x k ω)) '' P.S
      rw [hrun.step k ω]
      exact Set.mem_image_of_mem _ (hω k)
    exact (hrun.solver ω k (NDProblem.shift_admissible hκ ih hy)).1

/-- Almost surely, the constraints hold at every time. -/
theorem ExpRun.ae_constraint (hκ : P.toND.TerminalSet κ) (hrun : P.ExpRun ν κ μ x π r w)
    (h0 : ∀ ω, P.toND.Admissible (x 0 ω) (π 0 ω :: r 0 ω)) :
    ∀ᵐ ω ∂μ, ∀ k, (x k ω, π k ω (x k ω)) ∈ P.Z := by
  filter_upwards [hrun.ae_admissible hκ h0] with ω hω
  exact fun k => (hω k).1

section Closed

variable {Y : Type*} [MeasurableSpace Y] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {ex : Y → X} {ep : Y → X → U} {er : Y → List (X → U)} {y : ℕ → Ω → Y}
  (hκ : P.ExpTerminalLaw ν κ δ) (hν : ∀ᵐ b ∂ν, b ∈ P.S) (hrun : P.ExpRun ν κ μ x π r w)
  (h0 : ∀ ω, P.toND.Admissible (x 0 ω) (π 0 ω :: r 0 ω))
  (hx : ∀ k ω, x k ω = ex (y k ω)) (hπ : ∀ k ω, π k ω = ep (y k ω))
  (hr : ∀ k ω, r k ω = er (y k ω))
  (hL : Measurable fun σ : Y => ENNReal.ofReal (P.ℓ (ex σ) (ep σ (ex σ))))
  (hG : Measurable fun p : Y × W =>
    P.expCost ν (P.f (ex p.1) (ep p.1 (ex p.1)) p.2) (er p.1 ++ [κ]))
  (hy : ∀ k, Measurable (y k)) (hw : ∀ k, Measurable (w k))
  (hind : ∀ k, IndepFun (y k) (w k) μ) (hlaw : ∀ k, μ.map (w k) = ν)

include hκ hν hrun h0 hx hπ hr hL hG hy hw hind hlaw

omit [IsProbabilityMeasure μ] in
/-- The closed loop satisfies the drift inequality in expectation, with the expected cost of the
plan as the function `Φ`. -/
theorem ExpRun.drift :
    Chain.Drift μ ν
      (fun p : Y × W => P.expCost ν (P.f (ex p.1) (ep p.1 (ex p.1)) p.2) (er p.1 ++ [κ]))
      (fun σ : Y => ENNReal.ofReal (P.ℓ (ex σ) (ep σ (ex σ))))
      (fun σ : Y => P.expCost ν (ex σ) (ep σ :: er σ)) δ
      {σ : Y | P.toND.Admissible (ex σ) (ep σ :: er σ)} y w := by
  have hadm := hrun.ae_admissible hκ.toTerminalSet h0
  have hS : ∀ᵐ ω ∂μ, ∀ k, w k ω ∈ P.S := ae_all_iff.2 hrun.noise
  refine ⟨hG, hL, ?_, hy, hw, hind, hlaw, fun k => ?_, fun k => ?_⟩
  · intro σ hσ
    exact expCost_append_le hν hκ (ep σ :: er σ) (ex σ) hσ
  · filter_upwards [hadm] with ω hω
    have h := hω k
    simpa only [hx, hπ, hr] using h
  · filter_upwards [hadm, hS] with ω hω hSω
    have hstep : ex (y (k + 1) ω) = P.f (ex (y k ω)) (ep (y k ω) (ex (y k ω))) (w k ω) := by
      have h := hrun.step k ω
      simpa only [hx, hπ] using h
    have hk : P.toND.Admissible (ex (y k ω)) (ep (y k ω) :: er (y k ω)) := by
      have h := hω k
      simpa only [hx, hπ, hr] using h
    have hmem : ex (y (k + 1) ω) ∈ P.toND.F (ex (y k ω)) (ep (y k ω) (ex (y k ω))) := by
      show ex (y (k + 1) ω) ∈ P.f (ex (y k ω)) (ep (y k ω) (ex (y k ω))) '' P.S
      rw [hstep]
      exact Set.mem_image_of_mem _ (hSω k)
    have hs := NDProblem.shift_admissible hκ.toTerminalSet hk hmem
    have hsol := (hrun.solver ω k (by simpa only [hx, hr] using hs)).2
    simp only [hx, hπ, hr] at hsol
    show P.expCost ν (ex (y (k + 1) ω)) (ep (y (k + 1) ω) :: er (y (k + 1) ω)) ≤
      P.expCost ν (P.f (ex (y k ω)) (ep (y k ω) (ex (y k ω))) (w k ω)) (er (y k ω) ++ [κ])
    rw [← hstep]
    exact hsol

/-- **Expected cost of the closed loop.** For every `T`, the expected accumulated stage cost over
`T` steps is at most the expected cost of the initial plan plus `T δ`. -/
theorem ExpRun.sum_stage_le (T : ℕ) :
    ∑ k ∈ Finset.range T, ∫⁻ ω, ENNReal.ofReal (P.ℓ (x k ω) (π k ω (x k ω))) ∂μ ≤
      ∫⁻ ω, P.expCost ν (x 0 ω) (π 0 ω :: r 0 ω) ∂μ + T * δ := by
  have h := (ExpRun.drift hκ hν hrun h0 hx hπ hr hL hG hy hw hind hlaw).sum_le T
  simpa only [hx, hπ, hr] using h

/-- **Convergence without slack.** For `δ = 0` and a finite expected cost of the initial plan, the
stage cost converges to zero almost surely. -/
theorem ExpRun.ae_tendsto_stage (hδ : δ = 0)
    (hfin : ∫⁻ ω, P.expCost ν (x 0 ω) (π 0 ω :: r 0 ω) ∂μ ≠ ∞) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun k => ENNReal.ofReal (P.ℓ (x k ω) (π k ω (x k ω))))
      Filter.atTop (nhds 0) := by
  subst hδ
  have h := (ExpRun.drift hκ hν hrun h0 hx hπ hr hL hG hy hw hind hlaw).ae_tendsto_zero
    (by simpa only [hx, hπ, hr] using hfin)
  filter_upwards [h] with ω hω
  simpa only [hx, hπ] using hω

end Closed

end StochProblem

end LeanMPC
