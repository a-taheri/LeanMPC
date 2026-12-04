import LeanMPC.StochasticExpected
import LeanMPC.Examples.AdditiveDisturbance

/-!
# Expected cost with a random disturbance

The scalar system of `AdditiveDisturbance`, `x⁺ = x / 2 + u + w`, with `|x| ≤ 5`, `|u| ≤ 3`,
terminal set `{|x| ≤ 2}`, terminal law `u = -x / 4`, `ℓ x u = x² + u²` and `Vf x = 2 x²`, and the
disturbance `w = ±1` with probability `1 / 2` each (a Rademacher variable), whose law is `ν`.

* The terminal conditions in expectation hold with the slack `δ = 2` (`expTerminalLaw`). The
  slack is `2 E w² = 2`: the cross term `x w` has mean zero. The worst-case analysis of
  `AdditiveDisturbance` gives the slack `3`.
* Hence the expected accumulated stage cost of every closed loop over `T` steps is at most the
  expected cost of the initial plan plus `2 T` (`sum_stage_le`).
* The hypotheses of `sum_stage_le` are satisfiable, and are verified for the closed loop under the
  terminal law, with independent disturbances of law `ν` and an initial state in the terminal set
  (`terminal_loop_sum_le`): the solver is trivial, the stage cost and the cost of the shifted plan
  are measurable functions of the state, and the independence of the state and the next disturbance
  follows from `Chain.indepFun_of_adapted`.
-/

open LeanMPC MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace LeanMPC.Examples.ExpectedCost

open AdditiveDisturbance

/-- The law of the disturbance: `-1` and `1` with probability `1 / 2` each. -/
def ν : Measure ℝ := ENNReal.ofReal (1 / 2) • (Measure.dirac (-1) + Measure.dirac 1)

/-- The integral of a function against `ν` is the mean of its values at `-1` and `1`. -/
theorem lintegral_ν (g : ℝ → ℝ≥0∞) :
    ∫⁻ w, g w ∂ν = ENNReal.ofReal (1 / 2) * (g (-1) + g 1) := by
  simp [ν, lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, mul_add]

instance : IsProbabilityMeasure ν where
  measure_univ := by
    have h := lintegral_ν fun _ => 1
    simp only [lintegral_const, one_mul] at h
    rw [h, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

/-- The disturbance lies in `[-1, 1]` almost surely. -/
theorem ae_mem : ∀ᵐ b ∂ν, b ∈ problem.S := by
  refine Measure.ae_smul_measure ?_ _
  rw [ae_add_measure_iff]
  exact ⟨(ae_dirac_iff measurableSet_Icc).2 ⟨by norm_num, by norm_num⟩,
    (ae_dirac_iff measurableSet_Icc).2 ⟨by norm_num, by norm_num⟩⟩

/-- On the terminal set, in expectation, the terminal cost decreases by the stage cost up to the
slack `2`. -/
theorem expTerminalLaw : problem.ExpTerminalLaw ν κ 2 where
  toTerminalSet := terminalSet
  decrease x _ := by
    rw [lintegral_ν]
    show ENNReal.ofReal (x ^ 2 + κ x ^ 2) +
      ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (2 * (x / 2 + κ x + -1) ^ 2) +
        ENNReal.ofReal (2 * (x / 2 + κ x + 1) ^ 2)) ≤ ENNReal.ofReal (2 * x ^ 2) + 2
    have h1 : 0 ≤ x ^ 2 + κ x ^ 2 := by positivity
    have h2 : 0 ≤ 2 * (x / 2 + κ x + -1) ^ 2 := by positivity
    have h3 : 0 ≤ 2 * (x / 2 + κ x + 1) ^ 2 := by positivity
    have h4 : 0 ≤ 2 * x ^ 2 := by positivity
    rw [← ENNReal.ofReal_add h2 h3, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add h1 (by positivity), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_add h4 (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold κ
    nlinarith [sq_nonneg x]

section Closed

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {x : ℕ → Ω → ℝ} {π : ℕ → Ω → ℝ → ℝ} {r : ℕ → Ω → List (ℝ → ℝ)}
  {w : ℕ → Ω → ℝ} {y : ℕ → Ω → Y} {ex : Y → ℝ} {ep : Y → ℝ → ℝ} {er : Y → List (ℝ → ℝ)}

/-- **Expected cost of the closed loop.** For every closed loop of the problem driven by the
Rademacher disturbance, and every solver that does not anticipate the disturbance, the expected
accumulated stage cost over `T` steps is at most the expected cost of the initial plan plus
`2 T`. -/
theorem sum_stage_le (hrun : problem.ExpRun ν κ μ x π r w)
    (h0 : ∀ ω, problem.toND.Admissible (x 0 ω) (π 0 ω :: r 0 ω))
    (hx : ∀ k ω, x k ω = ex (y k ω)) (hπ : ∀ k ω, π k ω = ep (y k ω))
    (hr : ∀ k ω, r k ω = er (y k ω))
    (hL : Measurable fun σ : Y => ENNReal.ofReal (problem.ℓ (ex σ) (ep σ (ex σ))))
    (hG : Measurable fun p : Y × ℝ =>
      problem.expCost ν (problem.f (ex p.1) (ep p.1 (ex p.1)) p.2) (er p.1 ++ [κ]))
    (hy : ∀ k, Measurable (y k)) (hw : ∀ k, Measurable (w k))
    (hind : ∀ k, IndepFun (y k) (w k) μ) (hlaw : ∀ k, μ.map (w k) = ν) (T : ℕ) :
    ∑ k ∈ Finset.range T, ∫⁻ ω, ENNReal.ofReal (x k ω ^ 2 + π k ω (x k ω) ^ 2) ∂μ ≤
      ∫⁻ ω, problem.expCost ν (x 0 ω) (π 0 ω :: r 0 ω) ∂μ + T * 2 :=
  StochProblem.ExpRun.sum_stage_le expTerminalLaw ae_mem hrun h0 hx hπ hr hL hG hy hw hind
    hlaw T

end Closed

section Terminal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The closed loop under the terminal law: `x⁺ = x / 2 + κ x + w`. -/
def xs (x₀ : Ω → ℝ) (w : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => x₀
  | k + 1 => fun ω => xs x₀ w k ω / 2 + κ (xs x₀ w k ω) + w k ω

theorem measurable_xs {x₀ : Ω → ℝ} {w : ℕ → Ω → ℝ} (hx₀ : Measurable x₀)
    (hw : ∀ k, Measurable (w k)) : ∀ k, Measurable (xs x₀ w k) := by
  intro k
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    show Measurable fun ω => xs x₀ w k ω / 2 + κ (xs x₀ w k ω) + w k ω
    unfold κ
    have := hw k
    fun_prop

omit [MeasurableSpace Ω] in
/-- The state at time `k` is a function of the initial state and the disturbances before `k`. -/
theorem measurable_xs_info (x₀ : Ω → ℝ) (w : ℕ → Ω → ℝ) :
    ∀ k, Measurable[Chain.info x₀ w k] (xs x₀ w k) := by
  have hmono : ∀ k, Chain.info x₀ w k ≤ Chain.info x₀ w (k + 1) := fun k =>
    biSup_mono fun j hj => Set.Iic_subset_Iic.2 (Nat.le_succ k) hj
  have hnoise : ∀ j, Chain.noiseAlgebra x₀ w j ≤ Chain.info x₀ w j := fun j =>
    le_iSup₂_of_le j (Set.mem_Iic.2 le_rfl) le_rfl
  intro k
  induction k with
  | zero => exact measurable_iff_comap_le.2 (hnoise 0)
  | succ k ih =>
    have h1 : Measurable[Chain.info x₀ w (k + 1)] (xs x₀ w k) := ih.mono (hmono k) le_rfl
    have h2 : Measurable[Chain.info x₀ w (k + 1)] (w k) :=
      measurable_iff_comap_le.2 (hnoise (k + 1))
    show Measurable[Chain.info x₀ w (k + 1)]
      fun ω => xs x₀ w k ω / 2 + κ (xs x₀ w k ω) + w k ω
    unfold κ
    fun_prop

/-- The expected cost of the plan `[κ]` is a measurable function of the state. -/
theorem measurable_expCost : Measurable fun y : ℝ => problem.expCost ν y [κ] := by
  have e : (fun y : ℝ => problem.expCost ν y [κ]) = fun y => ENNReal.ofReal (y ^ 2 + κ y ^ 2) +
      ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (2 * (y / 2 + κ y + -1) ^ 2) +
        ENNReal.ofReal (2 * (y / 2 + κ y + 1) ^ 2)) := by
    funext y
    show ENNReal.ofReal (problem.ℓ y (κ y)) +
      ∫⁻ b, ENNReal.ofReal (problem.Vf (problem.f y (κ y) b)) ∂ν = _
    rw [lintegral_ν]
    rfl
  rw [e]
  unfold κ
  exact Measurable.add (Measurable.ennreal_ofReal (by fun_prop))
    (Measurable.const_mul (Measurable.add (Measurable.ennreal_ofReal (by fun_prop))
      (Measurable.ennreal_ofReal (by fun_prop))) _)

/-- **The closed loop under the terminal law.** The disturbances have the law `ν`, are independent
of each other and of the initial state, and the initial state lies in the terminal set. Then the
expected accumulated stage cost over `T` steps is at most the expected cost of the initial plan
plus `2 T`. All the hypotheses of `sum_stage_le` are verified. -/
theorem terminal_loop_sum_le {x₀ : Ω → ℝ} {w : ℕ → Ω → ℝ} (hx₀ : Measurable x₀)
    (hx₀b : ∀ ω, |x₀ ω| ≤ 2) (hw : ∀ k, Measurable (w k)) (hlaw : ∀ k, μ.map (w k) = ν)
    (hind : iIndep (Chain.noiseAlgebra x₀ w) μ) (T : ℕ) :
    ∑ k ∈ Finset.range T, ∫⁻ ω, ENNReal.ofReal (xs x₀ w k ω ^ 2 + κ (xs x₀ w k ω) ^ 2) ∂μ ≤
      ∫⁻ ω, problem.expCost ν (x₀ ω) [κ] ∂μ + T * 2 := by
  have hrun : problem.ExpRun ν κ μ (xs x₀ w) (fun _ _ => κ) (fun _ _ => []) w :=
    { noise := fun k => ae_of_ae_map (hw k).aemeasurable (by rw [hlaw k]; exact ae_mem)
      step := fun k ω => rfl
      solver := fun ω k h => ⟨h, le_rfl⟩ }
  have h0 : ∀ ω, problem.toND.Admissible (xs x₀ w 0 ω) (κ :: []) := by
    intro ω
    have hx : x₀ ω ∈ problem.Xf := hx₀b ω
    exact ⟨terminalSet.admissible _ hx, fun y hy => terminalSet.invariant _ hx y hy⟩
  have hL : Measurable fun σ : ℝ => ENNReal.ofReal (problem.ℓ σ (κ σ)) := by
    show Measurable fun σ : ℝ => ENNReal.ofReal (σ ^ 2 + κ σ ^ 2)
    unfold κ
    exact (by fun_prop : Measurable fun σ : ℝ => σ ^ 2 + (-σ / 4) ^ 2).ennreal_ofReal
  have hg : Measurable fun p : ℝ × ℝ => p.1 / 2 + κ p.1 + p.2 := by
    unfold κ
    fun_prop
  exact sum_stage_le (y := xs x₀ w) (ex := id) (ep := fun _ => κ) (er := fun _ => []) hrun h0
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hL (measurable_expCost.comp hg)
    (measurable_xs hx₀ hw)
    hw (fun k => Chain.indepFun_of_adapted hx₀ hw hind k (measurable_xs_info x₀ w k)) hlaw T

end Terminal

end LeanMPC.Examples.ExpectedCost
