import LeanMPC.Quadratic
import Mathlib.Analysis.Real.Sqrt

/-!
# Linear-quadratic designs and their exact terminal certificates

An `LQ n m q` is a model predictive control design for the linear system `x⁺ = A x + B u` with
`q` mixed linear constraints `C x + E u ≤ b`, stage cost `xᵀ Q x + uᵀ R u`, terminal cost
`xᵀ P x`, terminal set `{x | xᵀ P x ≤ α}` and terminal control law `u = K x`.

A `Certificate` consists of nonnegativity of four quadratic forms and of one vector `W j` per
constraint with `P (W j) = G j` and `α (G j ⬝ W j) ≤ (b j)²`, where `G = C + E K`. For rational
data, all of these are identities and inequalities between rational numbers.

Main results:
* `Certificate.terminalLaw`: a certificate implies the terminal conditions, hence every result of
  `LeanMPC.ClosedLoop` applies to the design,
* `Certificate.exists_violation`, `Certificate.level_maximal`: if
  `(b j)² < α' (G j ⬝ W j)`, then the terminal set of level `α'` contains a state at which the
  terminal control law violates constraint `j`,
* `Certificate.isGreatest_level`: if a constraint with a positive right-hand side is tight at
  the level of the design, this level is the greatest one at which the terminal control law
  satisfies the constraints on the terminal set,
* `Certificate.tendsto_zero`: convergence of the state to the origin.
-/

open Matrix

noncomputable section

namespace LeanMPC

/-- A linear-quadratic model predictive control design. -/
structure LQ (n m q : ℕ) where
  /-- system matrix -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- input matrix -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- state weight -/
  Q : Matrix (Fin n) (Fin n) ℝ
  /-- input weight -/
  R : Matrix (Fin m) (Fin m) ℝ
  /-- state part of the constraints `C x + E u ≤ b` -/
  C : Matrix (Fin q) (Fin n) ℝ
  /-- input part of the constraints `C x + E u ≤ b` -/
  E : Matrix (Fin q) (Fin m) ℝ
  /-- right-hand side of the constraints `C x + E u ≤ b` -/
  b : Fin q → ℝ
  /-- terminal gain -/
  K : Matrix (Fin m) (Fin n) ℝ
  /-- terminal weight -/
  P : Matrix (Fin n) (Fin n) ℝ
  /-- level of the terminal set -/
  α : ℝ

namespace LQ

variable {n m q : ℕ} (d : LQ n m q)

/-- Closed-loop matrix under the terminal gain. -/
def AK : Matrix (Fin n) (Fin n) ℝ := d.A + d.B * d.K

/-- Constraint matrix under the terminal gain. -/
def G : Matrix (Fin q) (Fin n) ℝ := d.C + d.E * d.K

/-- Decrease matrix `P - A_Kᵀ P A_K - Q - Kᵀ R K`. -/
def M : Matrix (Fin n) (Fin n) ℝ := d.P - d.AKᵀ * d.P * d.AK - d.Q - d.Kᵀ * d.R * d.K

/-- The model predictive control problem of the design. -/
def problem : Problem (Fin n → ℝ) (Fin m → ℝ) where
  f x u := d.A *ᵥ x + d.B *ᵥ u
  Z := {p | ∀ j, (d.C *ᵥ p.1 + d.E *ᵥ p.2) j ≤ d.b j}
  Xf := {x | quad d.P x ≤ d.α}
  ℓ x u := quad d.Q x + quad d.R u
  Vf x := quad d.P x

/-- The terminal control law `u = K x`. -/
def κ (x : Fin n → ℝ) : Fin m → ℝ := d.K *ᵥ x

theorem f_κ (x : Fin n → ℝ) : d.problem.f x (d.κ x) = d.AK *ᵥ x := by
  show d.A *ᵥ x + d.B *ᵥ (d.K *ᵥ x) = (d.A + d.B * d.K) *ᵥ x
  rw [mulVec_mulVec, add_mulVec]

theorem constraint_κ (x : Fin n → ℝ) (j : Fin q) :
    (d.C *ᵥ x + d.E *ᵥ d.κ x) j = d.G j ⬝ᵥ x := by
  have h : d.C *ᵥ x + d.E *ᵥ d.κ x = d.G *ᵥ x := by
    show d.C *ᵥ x + d.E *ᵥ (d.K *ᵥ x) = (d.C + d.E * d.K) *ᵥ x
    rw [mulVec_mulVec, add_mulVec]
  rw [h]
  rfl

/-- Exact certificate of the terminal ingredients of a linear-quadratic design. -/
structure Certificate where
  /-- the terminal weight is symmetric -/
  symm : d.Pᵀ = d.P
  /-- the terminal cost is nonnegative -/
  posP : ∀ x, 0 ≤ quad d.P x
  /-- the state cost is nonnegative -/
  posQ : ∀ x, 0 ≤ quad d.Q x
  /-- the input cost is nonnegative -/
  posR : ∀ u, 0 ≤ quad d.R u
  /-- the decrease matrix has a nonnegative quadratic form -/
  posM : ∀ x, 0 ≤ quad d.M x
  /-- one multiplier vector per constraint -/
  W : Matrix (Fin q) (Fin n) ℝ
  /-- the multiplier of constraint `j` solves `P w = G j` -/
  solve : ∀ j, d.P *ᵥ W j = d.G j
  /-- the origin satisfies the constraints -/
  bound : ∀ j, 0 ≤ d.b j
  /-- the level of the terminal set is admissible for constraint `j` -/
  level : ∀ j, d.α * (d.G j ⬝ᵥ W j) ≤ d.b j ^ 2

namespace Certificate

variable {d} (c : d.Certificate)

include c

theorem decrease (x : Fin n → ℝ) :
    quad d.Q x + quad d.R (d.K *ᵥ x) + quad d.P (d.AK *ᵥ x) ≤ quad d.P x := by
  have h := c.posM x
  unfold M at h
  rw [quad_sub, quad_sub, quad_sub, quad_conj, quad_conj] at h
  linarith

theorem ℓ_nonneg (x : Fin n → ℝ) (u : Fin m → ℝ) : 0 ≤ d.problem.ℓ x u :=
  add_nonneg (c.posQ x) (c.posR u)

theorem Vf_nonneg (x : Fin n → ℝ) : 0 ≤ d.problem.Vf x := c.posP x

/-- A certificate implies the terminal conditions for the terminal control law `u = K x`. -/
theorem terminalLaw : d.problem.TerminalLaw d.κ where
  admissible := by
    intro x hx
    have hx' : quad d.P x ≤ d.α := hx
    show ∀ j, (d.C *ᵥ x + d.E *ᵥ d.κ x) j ≤ d.b j
    intro j
    rw [d.constraint_κ x j]
    exact dotProduct_le_of_cert c.symm c.posP (c.solve j) (c.bound j) (c.level j) hx'
  invariant := by
    intro x hx
    have hx' : quad d.P x ≤ d.α := hx
    show quad d.P (d.problem.f x (d.κ x)) ≤ d.α
    rw [d.f_κ x]
    have h1 := c.decrease x
    have h2 := c.posQ x
    have h3 := c.posR (d.K *ᵥ x)
    linarith
  decrease := by
    intro x _
    show quad d.Q x + quad d.R (d.K *ᵥ x) + quad d.P (d.problem.f x (d.κ x)) ≤ quad d.P x
    rw [d.f_κ x]
    exact c.decrease x

/-- If `μ ‖x‖² ≤ xᵀ Q x` with `μ > 0`, the state converges to the origin along every run with
nonnegative summable tolerances. -/
theorem tendsto_zero {μ : ℝ} (hμ : 0 < μ) (hQ : ∀ x, μ * (x ⬝ᵥ x) ≤ quad d.Q x)
    {ε : ℕ → ℝ} {x : ℕ → Fin n → ℝ} {a : ℕ → Fin m → ℝ} {r : ℕ → List (Fin m → ℝ)}
    (hrun : d.problem.Run d.κ ε x a r) (h0 : d.problem.Admissible (x 0) (a 0 :: r 0))
    (hε0 : ∀ k, 0 ≤ ε k) (hε : Summable ε) : Filter.Tendsto x Filter.atTop (nhds 0) := by
  rw [tendsto_pi_nhds]
  intro i
  have h1 : Filter.Tendsto (fun k => μ * (x k i) ^ 2) Filter.atTop (nhds 0) :=
    hrun.tendsto_of_le_stage c.terminalLaw h0 c.ℓ_nonneg c.Vf_nonneg hε0 hε
      (fun y => μ * (y i) ^ 2) (fun y => mul_nonneg hμ.le (sq_nonneg _))
      (fun y u => by
        have h2 := mul_le_mul_of_nonneg_left (sq_le_dotProduct_self y i) hμ.le
        have h3 := hQ y
        have h4 := c.posR u
        show μ * (y i) ^ 2 ≤ quad d.Q y + quad d.R u
        linarith)
  have h5 : Filter.Tendsto (fun k => |x k i|) Filter.atTop (nhds 0) := by
    have h7 : Filter.Tendsto (fun k => μ * (x k i) ^ 2 / μ) Filter.atTop (nhds 0) := by
      have h8 := h1.div_const μ
      rwa [zero_div] at h8
    have h6 := (Real.continuous_sqrt.tendsto 0).comp h7
    rw [Real.sqrt_zero] at h6
    refine h6.congr (fun k => ?_)
    show Real.sqrt (μ * (x k i) ^ 2 / μ) = |x k i|
    rw [mul_div_cancel_left₀ _ hμ.ne', Real.sqrt_sq_eq_abs]
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr h5

theorem dot_W_nonneg (j : Fin q) : 0 ≤ d.G j ⬝ᵥ c.W j := by
  have hq : quad d.P (c.W j) = d.G j ⬝ᵥ c.W j := by
    unfold quad
    rw [c.solve j, dotProduct_comm]
  exact hq ▸ c.posP (c.W j)

/-- Beyond the level of a constraint, the terminal set contains a state at which the terminal
control law violates the constraint. -/
theorem exists_violation (j : Fin q) (hb : 0 < d.b j) {α' : ℝ}
    (hα' : d.b j ^ 2 < α' * (d.G j ⬝ᵥ c.W j)) :
    ∃ x : Fin n → ℝ, quad d.P x ≤ α' ∧ d.b j < d.G j ⬝ᵥ x := by
  have hs : 0 < d.G j ⬝ᵥ c.W j := by
    rcases (c.dot_W_nonneg j).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hα'
      nlinarith [sq_nonneg (d.b j)]
  exact exists_dotProduct_gt (c.solve j) hb hs hα'

/-- The same statement with the constraint set: the pair of the state and the terminal input
is not admissible. -/
theorem level_maximal (j : Fin q) (hb : 0 < d.b j) {α' : ℝ}
    (hα' : d.b j ^ 2 < α' * (d.G j ⬝ᵥ c.W j)) :
    ∃ x : Fin n → ℝ, quad d.P x ≤ α' ∧ (x, d.κ x) ∉ d.problem.Z := by
  obtain ⟨x, hx1, hx2⟩ := c.exists_violation j hb hα'
  refine ⟨x, hx1, fun hZ => ?_⟩
  have hj : (d.C *ᵥ x + d.E *ᵥ d.κ x) j ≤ d.b j := hZ j
  rw [d.constraint_κ x j] at hj
  linarith

/-- If a constraint is tight at the level of the design, no larger level is admissible. -/
theorem level_maximal_of_tight (j : Fin q) (hb : 0 < d.b j)
    (htight : d.α * (d.G j ⬝ᵥ c.W j) = d.b j ^ 2) {α' : ℝ} (hα' : d.α < α') :
    ∃ x : Fin n → ℝ, quad d.P x ≤ α' ∧ (x, d.κ x) ∉ d.problem.Z := by
  have hs : 0 < d.G j ⬝ᵥ c.W j := by
    rcases (c.dot_W_nonneg j).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at htight
      exact absurd htight (ne_of_lt (pow_pos hb 2))
  refine c.level_maximal j hb ?_
  rw [← htight]
  exact mul_lt_mul_of_pos_right hα' hs

/-- The level of the design is the greatest level at which the terminal control law satisfies
the constraints on the terminal set, as soon as one constraint with a positive right-hand side
is tight. -/
theorem isGreatest_level (j : Fin q) (hb : 0 < d.b j)
    (htight : d.α * (d.G j ⬝ᵥ c.W j) = d.b j ^ 2) :
    IsGreatest {α' : ℝ | ∀ x : Fin n → ℝ, quad d.P x ≤ α' → (x, d.κ x) ∈ d.problem.Z} d.α := by
  refine ⟨?_, ?_⟩
  · show ∀ x : Fin n → ℝ, quad d.P x ≤ d.α → (x, d.κ x) ∈ d.problem.Z
    intro x hx
    exact c.terminalLaw.admissible x hx
  · intro α' hα'
    have hα'' : ∀ x : Fin n → ℝ, quad d.P x ≤ α' → (x, d.κ x) ∈ d.problem.Z := hα'
    by_contra hlt
    obtain ⟨x, hx1, hx2⟩ := c.level_maximal_of_tight j hb htight (not_le.mp hlt)
    exact hx2 (hα'' x hx1)

end Certificate

end LQ

end LeanMPC
