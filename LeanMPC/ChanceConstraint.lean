import LeanMPC.LinearQuadratic
import LeanMPC.Chain
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Instances.Matrix

/-!
# Chance constraints for linear systems: the tube controller

The system is `x⁺ = A x + B u + w` with a random disturbance `w k`, which may be unbounded. The
constraints `C x + E u ≤ b` of a linear-quadratic design `d : LQ n m q` are required to hold with
probability at least `1 - p j` for row `j`, at every time (individual chance constraints).

**Tube controller (indirect feedback).** A nominal system `z⁺ = A z + B v` is controlled by a
deterministic model predictive controller, and the system receives the input `u = v + K (x - z)`
(`TubeLoop`). The nominal trajectory does not depend on the disturbance. The error `e = x - z`
starts at `0` and follows `e⁺ = (A + B K) e + w` (`TubeLoop.error_succ`). The constraint of row `j`
is the nominal constraint plus `(G e) j`, where `G = C + E K` (`TubeLoop.constraint_eq`).

* `chance_constraint_of_prs`: if the nominal trajectory satisfies the tightened constraint
  `(C z + E v) j ≤ b j - ρ j` and `P ((G e_k) j ≤ ρ j) ≥ 1 - p j` for all `k` (a probabilistic
  reachable set in the direction `G j`), then `P ((C x_k + E u_k) j ≤ b j) ≥ 1 - p j`.
* `nominal_constraint`: the tightened constraints hold at all times along every closed-loop run of
  the deterministic problem of the tightened design `d.tighten ρ` (`LeanMPC.ClosedLoop`), which
  has constraints `C x + E u ≤ b - ρ`. This is recursive feasibility of the deterministic
  controller.
* `NoiseBound`: the assumptions on the disturbance: independent in time, mean zero, with
  `E (g ⬝ w k)² ≤ gᵀ Ξ g`.
* `second_moment`, `prs_of_second_moment`: the probabilistic reachable set from the second moments
  of the disturbance. If `Θ` satisfies `(A + B K) Θ (A + B K)ᵀ + Ξ ≤ Θ` in the sense of quadratic
  forms (`lyap_of_psd` gives this from a matrix inequality), then `E (g ⬝ e k)² ≤ gᵀ Θ g` for all
  `k` and `g`. By Markov's inequality, every bound `ρ j > 0` with `(G j)ᵀ Θ (G j) ≤ p j ρ j²` has
  the required probability. This is the Chebyshev bound: it holds for every distribution with these
  moments, not only for a Gaussian one.
* `chance_constraint`, `chance_constraint_of_run`: the above together. The second one takes a
  closed-loop run of the deterministic problem of the tightened design, with its terminal
  certificate, as the nominal trajectory.

The initial state is the nominal initial state `z 0`, and the nominal trajectory is deterministic.
The probabilities are `μ.real` for a probability measure `μ`.
-/

open Matrix MeasureTheory ProbabilityTheory

noncomputable section

namespace LeanMPC

/-- The assumptions on a random disturbance sequence `w`: every `w k` is measurable, the
disturbances are independent of each other, every `w k` has mean zero, and
`E (g ⬝ w k)² ≤ gᵀ Ξ g` for every direction `g`. -/
structure NoiseBound {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (Ξ : Matrix (Fin n) (Fin n) ℝ) (w : ℕ → Ω → Fin n → ℝ) : Prop where
  measurable : ∀ k, Measurable (w k)
  indep : iIndepFun w μ
  mean : ∀ k g, ∫ ω, g ⬝ᵥ w k ω ∂μ = 0
  memLp : ∀ k g, MemLp (fun ω => g ⬝ᵥ w k ω) 2 μ
  second : ∀ k g, ∫ ω, (g ⬝ᵥ w k ω) ^ 2 ∂μ ≤ quad Ξ g

namespace LQ

variable {n m q : ℕ} (d : LQ n m q)

/-- The design whose constraints `C x + E u ≤ b` are tightened by `ρ`: `C x + E u ≤ b - ρ`. -/
def tighten (ρ : Fin q → ℝ) : LQ n m q := { d with b := fun j => d.b j - ρ j }

/-- Loosening the constraints by `ρ` and tightening them by `ρ` gives back the design. -/
theorem tighten_loosen (ρ : Fin q → ℝ) :
    ({ d with b := fun j => d.b j + ρ j } : LQ n m q).tighten ρ = d := by
  cases d
  simp [tighten]

variable {Ω : Type*}

/-- The tube controller applied to the system `x⁺ = A x + B u + w`. The nominal trajectory is
`(z, v)`. The system starts at the nominal state and receives the input `u = v + K (x - z)`. -/
structure TubeLoop (z : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) (x : ℕ → Ω → Fin n → ℝ)
    (u : ℕ → Ω → Fin m → ℝ) (w : ℕ → Ω → Fin n → ℝ) : Prop where
  init : ∀ ω, x 0 ω = z 0
  input : ∀ k ω, u k ω = v k + d.K *ᵥ (x k ω - z k)
  step : ∀ k ω, x (k + 1) ω = d.A *ᵥ x k ω + d.B *ᵥ u k ω + w k ω

variable {d} {z : ℕ → Fin n → ℝ} {v : ℕ → Fin m → ℝ} {x : ℕ → Ω → Fin n → ℝ}
  {u : ℕ → Ω → Fin m → ℝ} {w : ℕ → Ω → Fin n → ℝ}

/-- The error starts at zero. -/
theorem TubeLoop.error_zero (h : d.TubeLoop z v x u w) (ω : Ω) : x 0 ω - z 0 = 0 := by
  rw [h.init ω, sub_self]

/-- The error follows `e⁺ = (A + B K) e + w`. -/
theorem TubeLoop.error_succ (h : d.TubeLoop z v x u w)
    (hz : ∀ k, z (k + 1) = d.A *ᵥ z k + d.B *ᵥ v k) (k : ℕ) (ω : Ω) :
    x (k + 1) ω - z (k + 1) = d.AK *ᵥ (x k ω - z k) + w k ω := by
  rw [h.step k ω, hz k, h.input k ω]
  simp only [AK, add_mulVec, mulVec_add, mulVec_sub, ← mulVec_mulVec]
  abel

/-- The constraint is the nominal constraint plus `G e`. -/
theorem TubeLoop.constraint_eq (h : d.TubeLoop z v x u w) (k : ℕ) (ω : Ω) (j : Fin q) :
    (d.C *ᵥ x k ω + d.E *ᵥ u k ω) j =
      (d.C *ᵥ z k + d.E *ᵥ v k) j + d.G j ⬝ᵥ (x k ω - z k) := by
  have hvec : d.C *ᵥ x k ω + d.E *ᵥ u k ω =
      (d.C *ᵥ z k + d.E *ᵥ v k) + d.G *ᵥ (x k ω - z k) := by
    rw [h.input k ω]
    simp only [G, add_mulVec, mulVec_add, mulVec_sub, ← mulVec_mulVec]
    abel
  rw [hvec]
  rfl

/-- **Chance constraints from a probabilistic reachable set.** If the nominal trajectory satisfies
the tightened constraints and `(G e_k) j ≤ ρ j` with probability at least `1 - p j`, then the
constraint `j` holds with probability at least `1 - p j`. -/
theorem chance_constraint_of_prs [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (h : d.TubeLoop z v x u w) {ρ p : Fin q → ℝ}
    (hnom : ∀ k j, (d.C *ᵥ z k + d.E *ᵥ v k) j ≤ d.b j - ρ j)
    (hprs : ∀ k j, 1 - p j ≤ μ.real {ω | d.G j ⬝ᵥ (x k ω - z k) ≤ ρ j}) (k : ℕ) (j : Fin q) :
    1 - p j ≤ μ.real {ω | (d.C *ᵥ x k ω + d.E *ᵥ u k ω) j ≤ d.b j} := by
  refine (hprs k j).trans (measureReal_mono ?_)
  intro ω hω
  have h1 : d.G j ⬝ᵥ (x k ω - z k) ≤ ρ j := hω
  show (d.C *ᵥ x k ω + d.E *ᵥ u k ω) j ≤ d.b j
  rw [h.constraint_eq k ω j]
  linarith [hnom k j]

/-- **The tightened constraints hold for the closed loop of the deterministic problem.** For the
design tightened by `ρ`, with a terminal certificate, the nominal trajectory of every closed-loop
run with an admissible initial plan satisfies `(C z + E v) j ≤ b j - ρ j` at all times. -/
theorem nominal_constraint {ρ : Fin q → ℝ} (c : (d.tighten ρ).Certificate) {ε : ℕ → ℝ}
    {r : ℕ → List (Fin m → ℝ)}
    (hrun : (d.tighten ρ).problem.Run (d.tighten ρ).κ ε z v r)
    (h0 : (d.tighten ρ).problem.Admissible (z 0) (v 0 :: r 0)) (k : ℕ) (j : Fin q) :
    (d.C *ᵥ z k + d.E *ᵥ v k) j ≤ d.b j - ρ j :=
  hrun.constraint c.terminalLaw h0 k j

/-- The nominal trajectory of a closed-loop run of the tightened design follows
`z⁺ = A z + B v`. -/
theorem nominal_step {ρ : Fin q → ℝ} {ε : ℕ → ℝ} {r : ℕ → List (Fin m → ℝ)}
    (hrun : (d.tighten ρ).problem.Run (d.tighten ρ).κ ε z v r) (k : ℕ) :
    z (k + 1) = d.A *ᵥ z k + d.B *ᵥ v k :=
  hrun.step k

/-- The Lyapunov inequality for the error covariance bound, from a matrix inequality: if
`Θ - (A + B K) Θ (A + B K)ᵀ - Ξ` has a nonnegative quadratic form, then
`quad Θ ((A + B K)ᵀ g) + quad Ξ g ≤ quad Θ g` for every `g`. -/
theorem lyap_of_psd {Θ Ξ : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ g, 0 ≤ quad (Θ - d.AK * Θ * d.AKᵀ - Ξ) g) (g : Fin n → ℝ) :
    quad Θ (d.AKᵀ *ᵥ g) + quad Ξ g ≤ quad Θ g := by
  have h1 := h g
  rw [quad_sub, quad_sub] at h1
  have h2 := quad_conj d.AKᵀ Θ g
  rw [transpose_transpose] at h2
  linarith

section SecondMoment

variable [MeasurableSpace Ω]

theorem measurable_dotProduct (a : Fin n → ℝ) : Measurable fun e : Fin n → ℝ => a ⬝ᵥ e := by
  unfold dotProduct
  fun_prop

omit [MeasurableSpace Ω] in
/-- The error is a function of the disturbances before it: if `e 0 = 0` and
`e (k + 1) = (A + B K) e k + w k`, then `e k` is measurable for the σ-algebra generated by
`w 0, …, w (k - 1)`. -/
theorem error_measurable_past {e w : ℕ → Ω → Fin n → ℝ} (he0 : ∀ ω, e 0 ω = 0)
    (hstep : ∀ k ω, e (k + 1) ω = d.AK *ᵥ e k ω + w k ω) (k : ℕ) :
    Measurable[Chain.past w k] (e k) := by
  induction k with
  | zero =>
    have h0 : e 0 = fun _ => 0 := funext he0
    rw [h0]
    exact measurable_const
  | succ k ih =>
    have hmono : Chain.past w k ≤ Chain.past w (k + 1) :=
      biSup_mono fun j hj => Set.Iio_subset_Iio (Nat.le_succ k) hj
    have h1 : Measurable[Chain.past w (k + 1)] (e k) := ih.mono hmono le_rfl
    have h2 : Measurable[Chain.past w (k + 1)] (w k) :=
      measurable_iff_comap_le.2
        (le_iSup₂_of_le k (Set.mem_Iio.2 (Nat.lt_succ_self k)) le_rfl)
    have h3 : e (k + 1) = fun ω => d.AK *ᵥ e k ω + w k ω := funext (hstep k)
    have hmul : Measurable fun y : Fin n → ℝ => d.AK *ᵥ y :=
      (Continuous.matrix_mulVec continuous_const continuous_id).measurable
    rw [h3]
    exact (hmul.comp h1).add h2

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Second moments of the error.** Let `Θ` and `Ξ` be matrices with `0 ≤ gᵀ Θ g` and
`(A + B K) Θ (A + B K)ᵀ + Ξ ≤ Θ` in the sense of quadratic forms, that is
`quad Θ ((A + B K)ᵀ g) + quad Ξ g ≤ quad Θ g` for every `g`. If the error starts at zero, follows
`e⁺ = (A + B K) e + w`, and the disturbance satisfies `NoiseBound`, then
`E (g ⬝ e k)² ≤ quad Θ g` for every `k` and `g`. -/
theorem second_moment {Θ Ξ : Matrix (Fin n) (Fin n) ℝ} (hΘ : ∀ g, 0 ≤ quad Θ g)
    (hLyap : ∀ g, quad Θ (d.AKᵀ *ᵥ g) + quad Ξ g ≤ quad Θ g)
    {e w : ℕ → Ω → Fin n → ℝ} (he0 : ∀ ω, e 0 ω = 0)
    (hstep : ∀ k ω, e (k + 1) ω = d.AK *ᵥ e k ω + w k ω) (hn : NoiseBound μ Ξ w) :
    ∀ k g, MemLp (fun ω => g ⬝ᵥ e k ω) 2 μ ∧ ∫ ω, (g ⬝ᵥ e k ω) ^ 2 ∂μ ≤ quad Θ g := by
  have hem : ∀ k, Measurable (e k) := fun k =>
    (error_measurable_past (d := d) he0 hstep k).mono (Chain.past_le hn.measurable k) le_rfl
  have hind : ∀ k, IndepFun (e k) (w k) μ := fun k =>
    Chain.indepFun_of_past hn.measurable hn.indep k (error_measurable_past (d := d) he0 hstep k)
  intro k
  induction k with
  | zero =>
    intro g
    have h0 : ∀ ω, g ⬝ᵥ e 0 ω = 0 := fun ω => by rw [he0 ω, dotProduct_zero]
    refine ⟨?_, ?_⟩
    · have h : (fun ω => g ⬝ᵥ e 0 ω) = fun _ => (0 : ℝ) := funext h0
      rw [h]
      exact memLp_const 0
    · simp only [h0]
      simpa using hΘ g
  | succ k ih =>
    intro g
    set a := d.AKᵀ *ᵥ g with ha
    have hdot : ∀ ω, g ⬝ᵥ e (k + 1) ω = a ⬝ᵥ e k ω + g ⬝ᵥ w k ω := by
      intro ω
      rw [hstep k ω, dotProduct_add, dotProduct_mulVec, ha, mulVec_transpose]
    have hXY : IndepFun (fun ω => a ⬝ᵥ e k ω) (fun ω => g ⬝ᵥ w k ω) μ :=
      (hind k).comp (measurable_dotProduct a) (measurable_dotProduct g)
    obtain ⟨hX2, hXb⟩ := ih a
    have hY2 := hn.memLp k g
    have hXm : Measurable fun ω => a ⬝ᵥ e k ω := (measurable_dotProduct a).comp (hem k)
    have hYm : Measurable fun ω => g ⬝ᵥ w k ω :=
      (measurable_dotProduct g).comp (hn.measurable k)
    have hcross : ∫ ω, (a ⬝ᵥ e k ω) * (g ⬝ᵥ w k ω) ∂μ = 0 := by
      rw [hXY.integral_fun_mul_eq_mul_integral hXm.aestronglyMeasurable
        hYm.aestronglyMeasurable]
      have h0 := hn.mean k g
      simp [h0]
    have hsq : (fun ω => (g ⬝ᵥ e (k + 1) ω) ^ 2) = fun ω => (a ⬝ᵥ e k ω) ^ 2 +
        2 * ((a ⬝ᵥ e k ω) * (g ⬝ᵥ w k ω)) + (g ⬝ᵥ w k ω) ^ 2 := by
      funext ω
      rw [hdot ω]
      ring
    have hint1 : Integrable (fun ω => (a ⬝ᵥ e k ω) ^ 2) μ := hX2.integrable_sq
    have hint2 : Integrable (fun ω => (a ⬝ᵥ e k ω) * (g ⬝ᵥ w k ω)) μ := hX2.integrable_mul hY2
    have hint2' : Integrable (fun ω => 2 * ((a ⬝ᵥ e k ω) * (g ⬝ᵥ w k ω))) μ :=
      hint2.const_mul 2
    have hint3 : Integrable (fun ω => (g ⬝ᵥ w k ω) ^ 2) μ := hY2.integrable_sq
    have hI : Integrable
        (fun ω => (a ⬝ᵥ e k ω) ^ 2 + 2 * ((a ⬝ᵥ e k ω) * (g ⬝ᵥ w k ω))) μ := hint1.add hint2'
    refine ⟨?_, ?_⟩
    · have h : (fun ω => g ⬝ᵥ e (k + 1) ω) = fun ω => a ⬝ᵥ e k ω + g ⬝ᵥ w k ω := funext hdot
      rw [h]
      exact hX2.add hY2
    · rw [hsq, integral_add hI hint3, integral_add hint1 hint2', integral_const_mul, hcross]
      have h1 := hn.second k g
      have h2 := hLyap g
      linarith

/-- **Markov's inequality for a probabilistic reachable set.** If `E s² ≤ B` and `B ≤ p ρ²` with
`ρ > 0`, then `s ≤ ρ` with probability at least `1 - p`. -/
theorem prs_of_second_moment {s : Ω → ℝ} (hs : Measurable s)
    (hint : Integrable (fun ω => s ω ^ 2) μ) {B ρ p : ℝ} (hB : ∫ ω, s ω ^ 2 ∂μ ≤ B)
    (hρ : 0 < ρ) (hp : B ≤ p * ρ ^ 2) : 1 - p ≤ μ.real {ω | s ω ≤ ρ} := by
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ) (f := fun ω => s ω ^ 2)
    (Filter.Eventually.of_forall fun ω => sq_nonneg _) hint (ρ ^ 2)
  have hsub : {ω | ρ < s ω} ⊆ {ω | ρ ^ 2 ≤ s ω ^ 2} := fun ω hω => by
    have h : ρ < s ω := hω
    show ρ ^ 2 ≤ s ω ^ 2
    nlinarith
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have h3 : ρ ^ 2 * μ.real {ω | ρ ^ 2 ≤ s ω ^ 2} ≤ p * ρ ^ 2 := hmark.trans (hB.trans hp)
  have h4 : μ.real {ω | ρ ^ 2 ≤ s ω ^ 2} ≤ p := by
    by_contra hcon
    have h5 := not_le.1 hcon
    nlinarith
  have h1 : μ.real {ω | ρ < s ω} ≤ p := (measureReal_mono hsub).trans h4
  have hmeas : MeasurableSet {ω | ρ < s ω} := measurableSet_lt measurable_const hs
  have hcompl : {ω | s ω ≤ ρ} = {ω | ρ < s ω}ᶜ := by
    ext ω
    simp
  rw [hcompl, probReal_compl_eq_one_sub hmeas]
  linarith

/-- **Chance constraints for the tube controller.** The nominal trajectory satisfies the tightened
constraints, the disturbance satisfies `NoiseBound`, and `Θ` satisfies the Lyapunov inequality
for the error. Then every constraint `j` holds at every time with probability at least `1 - p j`,
whenever `ρ j > 0` and `(G j)ᵀ Θ (G j) ≤ p j ρ j²`. -/
theorem chance_constraint (h : d.TubeLoop z v x u w)
    (hz : ∀ k, z (k + 1) = d.A *ᵥ z k + d.B *ᵥ v k)
    {Θ Ξ : Matrix (Fin n) (Fin n) ℝ} (hΘ : ∀ g, 0 ≤ quad Θ g)
    (hLyap : ∀ g, quad Θ (d.AKᵀ *ᵥ g) + quad Ξ g ≤ quad Θ g) (hn : NoiseBound μ Ξ w)
    {ρ p : Fin q → ℝ} (hρ : ∀ j, 0 < ρ j) (hp : ∀ j, quad Θ (d.G j) ≤ p j * ρ j ^ 2)
    (hnom : ∀ k j, (d.C *ᵥ z k + d.E *ᵥ v k) j ≤ d.b j - ρ j) (k : ℕ) (j : Fin q) :
    1 - p j ≤ μ.real {ω | (d.C *ᵥ x k ω + d.E *ᵥ u k ω) j ≤ d.b j} := by
  have he0 : ∀ ω, (fun k ω => x k ω - z k) 0 ω = 0 := fun ω => h.error_zero ω
  have hstep : ∀ k ω, (fun k ω => x k ω - z k) (k + 1) ω =
      d.AK *ᵥ (fun k ω => x k ω - z k) k ω + w k ω := fun k ω => h.error_succ hz k ω
  have hmom := second_moment (d := d) (e := fun k ω => x k ω - z k) hΘ hLyap he0 hstep hn
  have hem : ∀ k, Measurable fun ω => x k ω - z k := fun k =>
    (error_measurable_past (d := d) (e := fun k ω => x k ω - z k) he0 hstep k).mono
      (Chain.past_le hn.measurable k) le_rfl
  refine chance_constraint_of_prs h hnom (fun k j => ?_) k j
  exact prs_of_second_moment ((measurable_dotProduct (d.G j)).comp (hem k))
    (hmom k (d.G j)).1.integrable_sq (hmom k (d.G j)).2 (hρ j) (hp j)

/-- **Chance constraints for the tube controller around a closed-loop run of the deterministic
problem.** The nominal trajectory is a closed-loop run of the problem of the design tightened by
`ρ`, which has a terminal certificate, with an admissible initial plan. -/
theorem chance_constraint_of_run (h : d.TubeLoop z v x u w) {ρ p : Fin q → ℝ}
    (c : (d.tighten ρ).Certificate) {ε : ℕ → ℝ} {r : ℕ → List (Fin m → ℝ)}
    (hrun : (d.tighten ρ).problem.Run (d.tighten ρ).κ ε z v r)
    (h0 : (d.tighten ρ).problem.Admissible (z 0) (v 0 :: r 0))
    {Θ Ξ : Matrix (Fin n) (Fin n) ℝ} (hΘ : ∀ g, 0 ≤ quad Θ g)
    (hLyap : ∀ g, quad Θ (d.AKᵀ *ᵥ g) + quad Ξ g ≤ quad Θ g) (hn : NoiseBound μ Ξ w)
    (hρ : ∀ j, 0 < ρ j) (hp : ∀ j, quad Θ (d.G j) ≤ p j * ρ j ^ 2) (k : ℕ) (j : Fin q) :
    1 - p j ≤ μ.real {ω | (d.C *ᵥ x k ω + d.E *ᵥ u k ω) j ≤ d.b j} :=
  chance_constraint h (nominal_step hrun) hΘ hLyap hn hρ hp (nominal_constraint c hrun h0) k j

end SecondMoment

end LQ

end LeanMPC
