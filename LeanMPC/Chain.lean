import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# A drift inequality in expectation

A state process `s k : Ω → S` is driven by a noise process `w k : Ω → W`. Every `w k` has the law
`ν` and is independent of `s k`: the state at time `k` is determined before `w k` is revealed.
A function `Φ ≥ 0` of the state, a stage cost `L ≥ 0` and a function `G` of the state and the noise
satisfy the drift inequality
`L σ + ∫ G (σ, b) dν(b) ≤ Φ σ + c`
on a set `𝒜` of states, and the next value `Φ (s (k + 1))` is bounded by `G (s k, w k)`. If the
state is in `𝒜` almost surely, then in expectation
`∑_{k < T} E L (s k) + E Φ (s T) ≤ E Φ (s 0) + T c` (`Drift.sum_le`).

All integrals are in `ℝ≥0∞`, so no integrability assumption is needed and no subtraction occurs.
The next state `s (k + 1)` is not required to be a function of `(s k, w k)`: only the inequality
`Φ (s (k + 1)) ≤ G (s k, w k)` is used. For a solver, this is the property that the new plan is not
worse than the shifted plan.

* `Drift.sum_le`: the expected accumulated stage cost is bounded,
* `Drift.tsum_le`, `Drift.ae_tsum_lt_top`, `Drift.ae_tendsto_zero`: for `c = 0` and a finite
  initial expectation, the stage cost is summable and converges to zero almost surely,
* `indepFun_of_adapted`: the independence of `s k` and `w k` holds when the noises are independent
  of each other and of the initial state, and `s k` is a function of the initial state and of the
  noises `w 0, …, w (k - 1)`,
* `indepFun_of_past`: the same for a deterministic initial state, from `iIndepFun w μ`.
-/

namespace LeanMPC

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Chain

variable {Ω S W : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace W]
  {μ : Measure Ω} {ν : Measure W}

/-- The expectation of a function of a state and an independent noise with law `ν` is the
iterated integral. -/
theorem lintegral_next [IsProbabilityMeasure μ] [SFinite ν] {G : S × W → ℝ≥0∞}
    (hG : Measurable G) {s : Ω → S} {w : Ω → W} (hs : Measurable s) (hw : Measurable w)
    (hind : IndepFun s w μ) (hlaw : μ.map w = ν) :
    ∫⁻ ω, G (s ω, w ω) ∂μ = ∫⁻ ω, (∫⁻ b, G (s ω, b) ∂ν) ∂μ := by
  have h1 : ∫⁻ ω, G (s ω, w ω) ∂μ = ∫⁻ p, G p ∂(μ.map fun ω => (s ω, w ω)) :=
    (lintegral_map hG (hs.prodMk hw)).symm
  rw [h1, (indepFun_iff_map_prod_eq_prod_map_map hs.aemeasurable hw.aemeasurable).1 hind, hlaw,
    lintegral_prod _ hG.aemeasurable]
  exact lintegral_map hG.lintegral_prod_right' hs

/-- One step of the drift inequality in expectation. -/
theorem drift_step [IsProbabilityMeasure μ] [SFinite ν] {G : S × W → ℝ≥0∞} (hG : Measurable G)
    {L Φ : S → ℝ≥0∞} (hL : Measurable L) {c : ℝ≥0∞} {𝒜 : Set S}
    (hdrift : ∀ σ ∈ 𝒜, L σ + ∫⁻ b, G (σ, b) ∂ν ≤ Φ σ + c)
    {s : Ω → S} {w : Ω → W} {Φ' : Ω → ℝ≥0∞} (hs : Measurable s) (hw : Measurable w)
    (hind : IndepFun s w μ) (hlaw : μ.map w = ν) (hmem : ∀ᵐ ω ∂μ, s ω ∈ 𝒜)
    (hle : ∀ᵐ ω ∂μ, Φ' ω ≤ G (s ω, w ω)) :
    ∫⁻ ω, L (s ω) ∂μ + ∫⁻ ω, Φ' ω ∂μ ≤ ∫⁻ ω, Φ (s ω) ∂μ + c := by
  have hLs : Measurable fun ω => L (s ω) := hL.comp hs
  calc ∫⁻ ω, L (s ω) ∂μ + ∫⁻ ω, Φ' ω ∂μ
      ≤ ∫⁻ ω, L (s ω) ∂μ + ∫⁻ ω, G (s ω, w ω) ∂μ := add_le_add le_rfl (lintegral_mono_ae hle)
    _ = ∫⁻ ω, (L (s ω) + ∫⁻ b, G (s ω, b) ∂ν) ∂μ := by
        rw [lintegral_next hG hs hw hind hlaw, lintegral_add_left hLs]
    _ ≤ ∫⁻ ω, (Φ (s ω) + c) ∂μ := lintegral_mono_ae (hmem.mono fun ω h => hdrift _ h)
    _ = ∫⁻ ω, Φ (s ω) ∂μ + c := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

/-- The hypotheses of the drift inequality in expectation along a state process `s` driven by a
noise process `w`. -/
structure Drift (μ : Measure Ω) (ν : Measure W) (G : S × W → ℝ≥0∞) (L Φ : S → ℝ≥0∞)
    (c : ℝ≥0∞) (𝒜 : Set S) (s : ℕ → Ω → S) (w : ℕ → Ω → W) : Prop where
  /-- measurability of `G` -/
  measurable_G : Measurable G
  /-- measurability of the stage cost -/
  measurable_L : Measurable L
  /-- the drift inequality on `𝒜` -/
  drift : ∀ σ ∈ 𝒜, L σ + ∫⁻ b, G (σ, b) ∂ν ≤ Φ σ + c
  /-- measurability of the state -/
  measurable_s : ∀ k, Measurable (s k)
  /-- measurability of the noise -/
  measurable_w : ∀ k, Measurable (w k)
  /-- the noise at time `k` is independent of the state at time `k` -/
  indep : ∀ k, IndepFun (s k) (w k) μ
  /-- the noise has the law `ν` -/
  law : ∀ k, μ.map (w k) = ν
  /-- the state lies in `𝒜` almost surely -/
  mem : ∀ k, ∀ᵐ ω ∂μ, s k ω ∈ 𝒜
  /-- the next value of `Φ` is bounded by `G` -/
  next : ∀ k, ∀ᵐ ω ∂μ, Φ (s (k + 1) ω) ≤ G (s k ω, w k ω)

namespace Drift

variable {G : S × W → ℝ≥0∞} {L Φ : S → ℝ≥0∞} {c : ℝ≥0∞} {𝒜 : Set S} {s : ℕ → Ω → S}
  {w : ℕ → Ω → W}

/-- **Drift in expectation.** `∑_{k < T} E L (s k) + E Φ (s T) ≤ E Φ (s 0) + T c`. -/
theorem sum_le_add [IsProbabilityMeasure μ] [SFinite ν] (h : Drift μ ν G L Φ c 𝒜 s w) (T : ℕ) :
    ∑ k ∈ Finset.range T, ∫⁻ ω, L (s k ω) ∂μ + ∫⁻ ω, Φ (s T ω) ∂μ ≤
      ∫⁻ ω, Φ (s 0 ω) ∂μ + T * c := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hT := drift_step h.measurable_G h.measurable_L h.drift (h.measurable_s T)
      (h.measurable_w T) (h.indep T) (h.law T) (h.mem T) (h.next T)
    rw [Finset.sum_range_succ]
    calc ∑ k ∈ Finset.range T, ∫⁻ ω, L (s k ω) ∂μ + ∫⁻ ω, L (s T ω) ∂μ +
          ∫⁻ ω, Φ (s (T + 1) ω) ∂μ
        = ∑ k ∈ Finset.range T, ∫⁻ ω, L (s k ω) ∂μ +
          (∫⁻ ω, L (s T ω) ∂μ + ∫⁻ ω, Φ (s (T + 1) ω) ∂μ) := add_assoc _ _ _
      _ ≤ ∑ k ∈ Finset.range T, ∫⁻ ω, L (s k ω) ∂μ + (∫⁻ ω, Φ (s T ω) ∂μ + c) :=
          add_le_add le_rfl hT
      _ = (∑ k ∈ Finset.range T, ∫⁻ ω, L (s k ω) ∂μ + ∫⁻ ω, Φ (s T ω) ∂μ) + c :=
          (add_assoc _ _ _).symm
      _ ≤ (∫⁻ ω, Φ (s 0 ω) ∂μ + T * c) + c := add_le_add ih le_rfl
      _ = ∫⁻ ω, Φ (s 0 ω) ∂μ + ((T + 1 : ℕ) : ℝ≥0∞) * c := by
          push_cast
          ring

/-- The expected accumulated stage cost over `T` steps is at most `E Φ (s 0) + T c`. -/
theorem sum_le [IsProbabilityMeasure μ] [SFinite ν] (h : Drift μ ν G L Φ c 𝒜 s w) (T : ℕ) :
    ∑ k ∈ Finset.range T, ∫⁻ ω, L (s k ω) ∂μ ≤ ∫⁻ ω, Φ (s 0 ω) ∂μ + T * c :=
  le_self_add.trans (h.sum_le_add T)

/-- Without slack, the series of the expected stage costs is bounded by `E Φ (s 0)`. -/
theorem tsum_le [IsProbabilityMeasure μ] [SFinite ν] (h : Drift μ ν G L Φ 0 𝒜 s w) :
    ∑' k, ∫⁻ ω, L (s k ω) ∂μ ≤ ∫⁻ ω, Φ (s 0 ω) ∂μ :=
  ENNReal.tsum_le_of_sum_range_le fun T => by simpa using h.sum_le T

/-- Without slack and with a finite initial expectation, the accumulated stage cost is finite
almost surely. -/
theorem ae_tsum_lt_top [IsProbabilityMeasure μ] [SFinite ν] (h : Drift μ ν G L Φ 0 𝒜 s w)
    (h0 : ∫⁻ ω, Φ (s 0 ω) ∂μ ≠ ∞) : ∀ᵐ ω ∂μ, ∑' k, L (s k ω) < ∞ := by
  have hm : ∀ k, Measurable fun ω => L (s k ω) := fun k => h.measurable_L.comp (h.measurable_s k)
  have h1 : ∫⁻ ω, ∑' k, L (s k ω) ∂μ = ∑' k, ∫⁻ ω, L (s k ω) ∂μ :=
    lintegral_tsum fun k => (hm k).aemeasurable
  have h2 : ∫⁻ ω, ∑' k, L (s k ω) ∂μ ≠ ∞ := ne_top_of_le_ne_top h0 (h1 ▸ h.tsum_le)
  have hmt : Measurable fun ω => ∑' k, L (s k ω) := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun T => Finset.measurable_sum _ fun k _ => hm k
  exact ae_lt_top hmt h2

/-- Without slack and with a finite initial expectation, the stage cost converges to zero almost
surely. -/
theorem ae_tendsto_zero [IsProbabilityMeasure μ] [SFinite ν] (h : Drift μ ν G L Φ 0 𝒜 s w)
    (h0 : ∫⁻ ω, Φ (s 0 ω) ∂μ ≠ ∞) :
    ∀ᵐ ω ∂μ, Filter.Tendsto (fun k => L (s k ω)) Filter.atTop (nhds 0) := by
  filter_upwards [h.ae_tsum_lt_top h0] with ω hω
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne

end Drift

/-- The σ-algebras generated by the initial state `s₀` and by the noises `w 0, w 1, …`, indexed by
`0, 1, 2, …`. -/
abbrev noiseAlgebra {S₀ : Type*} [MeasurableSpace S₀] (s₀ : Ω → S₀) (w : ℕ → Ω → W) :
    ℕ → MeasurableSpace Ω
  | 0 => MeasurableSpace.comap s₀ inferInstance
  | k + 1 => MeasurableSpace.comap (w k) inferInstance

/-- The information available at time `k`, before `w k` is revealed: the σ-algebra generated by the
initial state and the noises `w 0, …, w (k - 1)`. -/
abbrev info {S₀ : Type*} [MeasurableSpace S₀] (s₀ : Ω → S₀) (w : ℕ → Ω → W) (k : ℕ) :
    MeasurableSpace Ω :=
  ⨆ j ∈ Set.Iic k, noiseAlgebra s₀ w j

/-- **Non-anticipativity.** If the initial state and the noises are independent, a quantity that
depends only on the initial state and on the noises `w 0, …, w (k - 1)` is independent of
`w k`. -/
theorem indepFun_of_adapted {S₀ S' : Type*} [MeasurableSpace S₀] [MeasurableSpace S']
    {s₀ : Ω → S₀} {w : ℕ → Ω → W} (hs₀ : Measurable s₀) (hw : ∀ k, Measurable (w k))
    (hind : iIndep (noiseAlgebra s₀ w) μ) {s : Ω → S'} (k : ℕ)
    (hs : Measurable[info s₀ w k] s) : IndepFun s (w k) μ := by
  have hle : ∀ i, noiseAlgebra s₀ w i ≤ ‹MeasurableSpace Ω› := by
    intro i
    cases i with
    | zero => exact hs₀.comap_le
    | succ j => exact (hw j).comap_le
  have h1 : Indep (info s₀ w k) (noiseAlgebra s₀ w (k + 1)) μ := by
    have h := indep_iSup_of_disjoint hle hind (S := Set.Iic k) (T := {k + 1})
      (by simp [Set.disjoint_singleton_right])
    simpa [info] using h
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left h1 hs.comap_le

/-- The σ-algebra generated by the noises `w 0, …, w (k - 1)`, for a deterministic initial
state. -/
abbrev past (w : ℕ → Ω → W) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ Set.Iio k, MeasurableSpace.comap (w j) inferInstance

theorem past_le {w : ℕ → Ω → W} (hw : ∀ k, Measurable (w k)) (k : ℕ) :
    past w k ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun j _ => (hw j).comap_le

/-- **Non-anticipativity for a deterministic initial state.** If the noises `w 0, w 1, …` are
independent, a quantity that depends only on `w 0, …, w (k - 1)` is independent of `w k`. -/
theorem indepFun_of_past {S' : Type*} [MeasurableSpace S'] {w : ℕ → Ω → W}
    (hw : ∀ k, Measurable (w k)) (hind : iIndepFun w μ) {s : Ω → S'} (k : ℕ)
    (hs : Measurable[past w k] s) : IndepFun s (w k) μ := by
  have hle : ∀ i, MeasurableSpace.comap (w i) (inferInstance : MeasurableSpace W) ≤
      ‹MeasurableSpace Ω› := fun i => (hw i).comap_le
  have h1 : Indep (past w k) (MeasurableSpace.comap (w k) inferInstance) μ := by
    have h := indep_iSup_of_disjoint hle hind.iIndep (S := Set.Iio k) (T := {k})
      (by simp [Set.disjoint_singleton_right])
    simpa [past] using h
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left h1 hs.comap_le

end Chain

end LeanMPC
