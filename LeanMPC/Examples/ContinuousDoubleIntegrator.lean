import LeanMPC.ClosedLoop
import LeanMPC.ContinuousTime

/-!
# Example: the continuous-time double integrator

The system `p' = ν`, `ν' = u` with the input held constant over the sampling period `δ = 1` has
the exact flow `φ t (p, ν) u = (p + ν t + u t² / 2, ν + u t)`. For `t = 1` this is the discrete-time
model `x⁺ = A x + B u` with `A = [[1, 1], [0, 1]]` and `B = [1/2, 1]ᵀ` of the double-integrator
example of the library, with the same terminal ingredients `K`, `P` and `α = 2655 / 986`.

The constraints `|p| ≤ 5`, `|ν| ≤ 5` are required at *every* time, and `|u| ≤ 1`.

* `sampled_constraints_not_enough`: the constraints at the sampling instants do not imply them
  between the sampling instants.
* `terminalLaw`: the terminal conditions hold for the constraints at every time.
* `Vf_nonneg`, `sigma_le`: the facts used for the closed-loop statements, which are in
  `ContinuousTimeRun.lean` (`closed_loop_continuous`: the closed loop satisfies the constraints at
  every time `t ≥ 0`; `closed_loop_tendsto`: `p(t)² + ν(t)²` converges to zero as `t → ∞`).
-/

namespace LeanMPC.Examples.ContinuousDoubleIntegrator

open LeanMPC

/-- Flow of `p' = ν`, `ν' = u` under the constant input `u`. -/
noncomputable def flow (t : ℝ) (x : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  (x.1 + x.2 * t + u * t ^ 2 / 2, x.2 + u * t)

/-- The flow satisfies the flow and semigroup laws. -/
noncomputable def sys : Flow (ℝ × ℝ) ℝ where
  φ := flow
  zero := by
    intro x u
    simp [flow]
  add := by
    intro x u s t _ _
    ext <;> simp [flow] <;> ring

/-- With the sampling period one, the exact model is the discrete-time model of the example
`x⁺ = A x + B u`. -/
theorem flow_one (x : ℝ × ℝ) (u : ℝ) :
    flow 1 x u = (x.1 + x.2 + u / 2, x.2 + u) := by
  simp [flow]

/-- Terminal cost `x' P x` with `P = [[5/2, 6/5], [6/5, 27/10]]`. -/
noncomputable def Vf (x : ℝ × ℝ) : ℝ := 5 / 2 * x.1 ^ 2 + 12 / 5 * x.1 * x.2 + 27 / 10 * x.2 ^ 2

/-- Terminal control law `u = K x` with `K = [-2/5, -1]`. -/
noncomputable def κ (x : ℝ × ℝ) : ℝ := -(2 / 5) * x.1 - x.2

/-- The sampled-data problem: sampling period one, state constraint required at every time. -/
noncomputable def data : SampledData (ℝ × ℝ) ℝ where
  sys := sys
  δ := 1
  hδ := one_pos
  Xc := {x | |x.1| ≤ 5 ∧ |x.2| ≤ 5}
  Uc := {u | |u| ≤ 1}
  Xf := {x | Vf x ≤ 2655 / 986}
  ℓ x u := x.1 ^ 2 + x.2 ^ 2 + u ^ 2
  Vf := Vf

/-- The constraints at the sampling instants do not imply the constraints between them: from a
state and an input that satisfy the constraints at times `0` and `1`, the position leaves
`[-5, 5]` at time `1/2`. -/
theorem sampled_constraints_not_enough :
    ∃ (x : ℝ × ℝ) (u : ℝ), (|x.1| ≤ 5 ∧ |x.2| ≤ 5) ∧ |u| ≤ 1 ∧
      (|(flow 1 x u).1| ≤ 5 ∧ |(flow 1 x u).2| ≤ 5) ∧ (x, u) ∉ data.problem.Z := by
  refine ⟨(499 / 100, 1 / 10), -1 / 5, ?_, ?_, ?_, ?_⟩
  · norm_num [abs_le]
  · norm_num [abs_le]
  · norm_num [flow, abs_le]
  · intro h
    have hz := (data.mem_Z).1 h
    have h' := hz.2 (1 / 2) (by norm_num) (by norm_num [data])
    have h1 : |(flow (1 / 2) ((499 / 100 : ℝ), (1 / 10 : ℝ)) (-1 / 5)).1| ≤ 5 := h'.1
    norm_num [flow, abs_le] at h1

/-- The terminal cost decreases by at least the stage cost under the terminal control law. -/
theorem decrease_aux (x : ℝ × ℝ) :
    x.1 ^ 2 + x.2 ^ 2 + κ x ^ 2 + Vf (flow 1 x (κ x)) ≤ Vf x := by
  simp only [Vf, κ, flow]
  nlinarith [sq_nonneg (x.1 + 10 / 19 * x.2), sq_nonneg x.2]

/-- On the terminal set, the terminal control law is bounded by `1`, and the position and the
velocity by `5/4`. -/
theorem bounds {x : ℝ × ℝ} (hx : Vf x ≤ 2655 / 986) :
    |κ x| ≤ 1 ∧ |x.1| ≤ 5 / 4 ∧ |x.2| ≤ 5 / 4 := by
  simp only [Vf, κ] at *
  have h1 : (2 / 5 * x.1 + x.2) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (202 * x.1 + 12 * x.2)]
  have h2 : x.1 ^ 2 ≤ 3 / 2 := by nlinarith [sq_nonneg (270 * x.2 + 120 * x.1)]
  have h3 : x.2 ^ 2 ≤ 3 / 2 := by nlinarith [sq_nonneg (120 * x.2 + 250 * x.1)]
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith

/-- On the terminal set, the terminal control law satisfies the constraints at every time of the
sampling interval. -/
theorem admissible_aux {x : ℝ × ℝ} (hx : Vf x ≤ 2655 / 986) :
    (x, κ x) ∈ data.problem.Z := by
  obtain ⟨hκ, hp, hv⟩ := bounds hx
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  obtain ⟨hv1, hv2⟩ := abs_le.1 hv
  obtain ⟨hκ1, hκ2⟩ := abs_le.1 hκ
  refine (data.mem_Z).2 ⟨hκ, fun s hs0 hs1 => ?_⟩
  have hs1' : s ≤ 1 := hs1
  show |(flow s x (κ x)).1| ≤ 5 ∧ |(flow s x (κ x)).2| ≤ 5
  simp only [flow]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have e1 : 0 ≤ (x.2 + 5 / 4) * s := mul_nonneg (by linarith) hs0
  have e2 : 0 ≤ (5 / 4 - x.2) * s := mul_nonneg (by linarith) hs0
  have e3 : 0 ≤ (κ x + 1) * s ^ 2 := mul_nonneg (by linarith) (sq_nonneg s)
  have e4 : 0 ≤ (1 - κ x) * s ^ 2 := mul_nonneg (by linarith) (sq_nonneg s)
  have e5 : 0 ≤ (κ x + 1) * s := mul_nonneg (by linarith) hs0
  have e6 : 0 ≤ (1 - κ x) * s := mul_nonneg (by linarith) hs0
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> nlinarith

/-- The terminal set is invariant under the terminal control law. -/
theorem invariant_aux {x : ℝ × ℝ} (hx : Vf x ≤ 2655 / 986) :
    Vf (flow 1 x (κ x)) ≤ 2655 / 986 := by
  have h := decrease_aux x
  nlinarith [sq_nonneg x.1, sq_nonneg x.2, sq_nonneg (κ x)]

/-- **Terminal conditions** for the sampled-data problem with the constraints at every time, with
the same `K`, `P` and `α` as the discrete-time example. -/
theorem terminalLaw : data.problem.TerminalLaw κ where
  admissible _ hx := admissible_aux hx
  invariant _ hx := invariant_aux hx
  decrease x _ := decrease_aux x

/-- The terminal cost is nonnegative. -/
theorem Vf_nonneg (x : ℝ × ℝ) : 0 ≤ Vf x := by
  simp only [Vf]
  nlinarith [sq_nonneg (x.1 + 12 / 25 * x.2), sq_nonneg x.2]

/-- Between the sampling instants, `p² + ν²` is at most five times the stage cost. -/
theorem sigma_le (x : ℝ × ℝ) (u s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (flow s x u).1 ^ 2 + (flow s x u).2 ^ 2 ≤ 5 * (x.1 ^ 2 + x.2 ^ 2 + u ^ 2) := by
  simp only [flow]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hs4 : s ^ 4 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.2 hs2)]
  have hA : x.2 ^ 2 * s ^ 2 ≤ x.2 ^ 2 := by nlinarith [sq_nonneg x.2]
  have hB : u ^ 2 * s ^ 4 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
  have hC : u ^ 2 * s ^ 2 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
  nlinarith [sq_nonneg (x.1 - x.2 * s), sq_nonneg (x.1 - u * s ^ 2 / 2),
    sq_nonneg (x.2 * s - u * s ^ 2 / 2), sq_nonneg (x.2 - u * s), sq_nonneg x.1, sq_nonneg x.2,
    sq_nonneg u]


end LeanMPC.Examples.ContinuousDoubleIntegrator
