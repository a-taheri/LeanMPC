import LeanMPC.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Sampled-data MPC for continuous-time systems

A continuous-time system `x' = f_c(x, u)` is controlled by a piecewise constant input with
sampling period `δ > 0`. Its solution under a constant input is the *flow* `φ t x u`. The MPC
problem at the sampling instants is the discrete-time `Problem` whose dynamics is the flow map
`φ δ`, and whose constraint set contains exactly the pairs `(x, u)` for which the input is
allowed and the solution stays in the state constraint at *every* time of the sampling interval.

Hence every result of the library for `Problem` applies to the sampled problem, and the new
statements of this file concern what happens between the sampling instants. They need only the
`Problem` structure and its admissibility predicate, not the closed-loop theorems (see
`ContinuousTimeRun.lean` for the statements about `Run`):

* `traj_mem`: the continuous-time trajectory of every closed-loop sequence satisfies the
  state and input constraints at every time `t ≥ 0`;
* `traj_sample`, `junction`: the trajectory passes through the states `x k` at the times `k δ`;
* `traj_tendsto`: a function of the state that is dominated by the stage cost converges to zero
  as `t → ∞`, not only at the sampling instants.

No ODE theory is used: the flow is an abstract family of maps with `φ 0 = id` and the semigroup
law, and the sampling period, the cost and the constraints are data.
-/

namespace LeanMPC

/-- A continuous-time system under a constant input. `φ t x u` is the state at time `t` of the
solution that starts at `x` when the input is held at `u`. `zero` and `add` are the flow and
semigroup laws. -/
structure Flow (X U : Type*) where
  /-- state at time `t` from `x` under the constant input `u` -/
  φ : ℝ → X → U → X
  zero : ∀ (x : X) (u : U), φ 0 x u = x
  add : ∀ (x : X) (u : U) (s t : ℝ), 0 ≤ s → 0 ≤ t → φ (s + t) x u = φ s (φ t x u) u

/-- Data of a sampled-data MPC problem: a flow, a sampling period, the state and input
constraints (required at every time), the terminal set, the stage cost and the terminal cost. The
stage cost can be the integral of a running cost over one sampling period. -/
structure SampledData (X U : Type*) where
  sys : Flow X U
  /-- sampling period -/
  δ : ℝ
  hδ : 0 < δ
  /-- state constraint, required at every time -/
  Xc : Set X
  /-- input constraint -/
  Uc : Set U
  /-- terminal set -/
  Xf : Set X
  /-- stage cost of one sampling period -/
  ℓ : X → U → ℝ
  /-- terminal cost -/
  Vf : X → ℝ

namespace SampledData

variable {X U : Type*} (S : SampledData X U)

/-- The MPC problem at the sampling instants. The pair `(x, u)` satisfies the constraints if the
input is allowed and the solution under the constant input `u` satisfies the state constraint at
every time of the sampling interval `[0, δ]`. -/
def problem : Problem X U where
  f x u := S.sys.φ S.δ x u
  Z := {z | z.2 ∈ S.Uc ∧ ∀ s : ℝ, 0 ≤ s → s ≤ S.δ → S.sys.φ s z.1 z.2 ∈ S.Xc}
  Xf := S.Xf
  ℓ := S.ℓ
  Vf := S.Vf

theorem mem_Z {x : X} {u : U} :
    (x, u) ∈ S.problem.Z ↔
      u ∈ S.Uc ∧ ∀ s : ℝ, 0 ≤ s → s ≤ S.δ → S.sys.φ s x u ∈ S.Xc := Iff.rfl

theorem mem_Z_of_admissible {x : X} {u : U} {us : List U}
    (h : S.problem.Admissible x (u :: us)) : (x, u) ∈ S.problem.Z :=
  ((S.problem.admissible_cons x u us).1 h).1

/-- Index of the sampling interval `[k δ, (k + 1) δ)` that contains `t`. -/
noncomputable def idx (t : ℝ) : ℕ := ⌊t / S.δ⌋₊

/-- Continuous-time state trajectory of a sampled closed loop with states `x k` and applied
inputs `a k`: on `[k δ, (k + 1) δ)` it is the solution from `x k` under the constant input `a k`. -/
noncomputable def traj (x : ℕ → X) (a : ℕ → U) (t : ℝ) : X :=
  S.sys.φ (t - S.idx t * S.δ) (x (S.idx t)) (a (S.idx t))

/-- Continuous-time (piecewise constant) input signal of a sampled closed loop. -/
noncomputable def input (a : ℕ → U) (t : ℝ) : U := a (S.idx t)

theorem idx_mul_le {t : ℝ} (ht : 0 ≤ t) : (S.idx t : ℝ) * S.δ ≤ t := by
  have h1 : (S.idx t : ℝ) ≤ t / S.δ := Nat.floor_le (div_nonneg ht S.hδ.le)
  calc (S.idx t : ℝ) * S.δ ≤ (t / S.δ) * S.δ := mul_le_mul_of_nonneg_right h1 S.hδ.le
    _ = t := div_mul_cancel₀ t S.hδ.ne'

theorem lt_idx_succ_mul (t : ℝ) : t < ((S.idx t : ℝ) + 1) * S.δ := by
  have h1 : t / S.δ < (S.idx t : ℝ) + 1 := Nat.lt_floor_add_one (t / S.δ)
  calc t = (t / S.δ) * S.δ := (div_mul_cancel₀ t S.hδ.ne').symm
    _ < ((S.idx t : ℝ) + 1) * S.δ := mul_lt_mul_of_pos_right h1 S.hδ

theorem idx_of_mem {k : ℕ} {t : ℝ} (h1 : (k : ℝ) * S.δ ≤ t) (h2 : t < ((k : ℝ) + 1) * S.δ) :
    S.idx t = k := by
  have ht : 0 ≤ t := le_trans (mul_nonneg (Nat.cast_nonneg k) S.hδ.le) h1
  unfold idx
  rw [Nat.floor_eq_iff (div_nonneg ht S.hδ.le)]
  exact ⟨(le_div_iff₀ S.hδ).2 h1, (div_lt_iff₀ S.hδ).2 h2⟩

/-- On the sampling interval `[k δ, (k + 1) δ)` the trajectory is the solution from `x k` under
the constant input `a k`. -/
theorem traj_eq (x : ℕ → X) (a : ℕ → U) {k : ℕ} {t : ℝ} (h1 : (k : ℝ) * S.δ ≤ t)
    (h2 : t < ((k : ℝ) + 1) * S.δ) :
    S.traj x a t = S.sys.φ (t - k * S.δ) (x k) (a k) := by
  unfold traj
  rw [S.idx_of_mem h1 h2]

/-- The trajectory passes through the state `x k` at the time `k δ`. -/
theorem traj_sample (x : ℕ → X) (a : ℕ → U) (k : ℕ) : S.traj x a (k * S.δ) = x k := by
  have h2 : (k : ℝ) * S.δ < ((k : ℝ) + 1) * S.δ := by nlinarith [S.hδ]
  rw [S.traj_eq x a le_rfl h2, sub_self, S.sys.zero]

/-- At the end of the interval `[k δ, (k + 1) δ]` the solution reaches the next state, which is
the left limit of the trajectory at `(k + 1) δ`. -/
theorem junction {x : ℕ → X} {a : ℕ → U}
    (hstep : ∀ k, x (k + 1) = S.problem.f (x k) (a k)) (k : ℕ) :
    S.sys.φ S.δ (x k) (a k) = x (k + 1) := (hstep k).symm

/-- **Constraints at every time.** If the plans of a sampled closed loop are admissible at every
sampling instant, the continuous-time trajectory satisfies the state constraint and the input
signal the input constraint at every time `t ≥ 0`, not only at the sampling instants. -/
theorem traj_mem {x : ℕ → X} {a : ℕ → U} {r : ℕ → List U}
    (hadm : ∀ k, S.problem.Admissible (x k) (a k :: r k)) {t : ℝ} (ht : 0 ≤ t) :
    S.traj x a t ∈ S.Xc ∧ S.input a t ∈ S.Uc := by
  obtain ⟨hu, hx⟩ := (S.mem_Z).1 (S.mem_Z_of_admissible (hadm (S.idx t)))
  refine ⟨hx _ ?_ ?_, hu⟩
  · have := S.idx_mul_le ht
    linarith
  · have := S.lt_idx_succ_mul t
    nlinarith

/-- **Convergence in continuous time.** Let `σ` be nonnegative and dominated on the constraint
set, up to the factor `L`, by the stage cost along the whole sampling interval. If the stage cost
along the closed loop converges to zero, then `σ` of the continuous-time trajectory converges to
zero as `t → ∞`. -/
theorem traj_tendsto {x : ℕ → X} {a : ℕ → U} {r : ℕ → List U}
    (hadm : ∀ k, S.problem.Admissible (x k) (a k :: r k))
    (hstage : Filter.Tendsto (fun k => S.ℓ (x k) (a k)) Filter.atTop (nhds 0))
    {σ : X → ℝ} (hσ : ∀ x, 0 ≤ σ x) {L : ℝ}
    (hL : ∀ (x : X) (u : U), (x, u) ∈ S.problem.Z → ∀ s : ℝ, 0 ≤ s → s ≤ S.δ →
      σ (S.sys.φ s x u) ≤ L * S.ℓ x u) :
    Filter.Tendsto (fun t => σ (S.traj x a t)) Filter.atTop (nhds 0) := by
  have hidx : Filter.Tendsto S.idx Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.2 fun K => ⟨K * S.δ, fun t ht => ?_⟩
    exact Nat.le_floor ((le_div_iff₀ S.hδ).2 ht)
  have hcomp : Filter.Tendsto (fun t => L * S.ℓ (x (S.idx t)) (a (S.idx t)))
      Filter.atTop (nhds 0) := by
    simpa using (hstage.comp hidx).const_mul L
  refine squeeze_zero' ?_ ?_ hcomp
  · exact Filter.Eventually.of_forall fun t => hσ _
  · filter_upwards [Filter.eventually_ge_atTop 0] with t ht
    refine hL _ _ (S.mem_Z_of_admissible (hadm (S.idx t))) _ ?_ ?_
    · have := S.idx_mul_le ht
      linarith
    · have := S.lt_idx_succ_mul t
      nlinarith

end SampledData

end LeanMPC
