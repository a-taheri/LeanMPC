import LeanMPC.Examples.ContinuousDoubleIntegrator
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The flow of the continuous-time double integrator solves the differential equation

`flow` of `ContinuousDoubleIntegrator.lean` is the closed-form solution of `p' = ν`, `ν' = u`
under a constant input `u`: the derivative of the position is the current velocity, and the
derivative of the velocity is the input.
-/

namespace LeanMPC.Examples.ContinuousDoubleIntegrator

theorem flow_hasDerivAt (x : ℝ × ℝ) (u t : ℝ) :
    HasDerivAt (fun s => (flow s x u).1) (flow t x u).2 t ∧
      HasDerivAt (fun s => (flow s x u).2) u t := by
  have hid : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h1 : HasDerivAt (fun s : ℝ => x.2 * s) x.2 t := by simpa using hid.const_mul x.2
  have h2 : HasDerivAt (fun s : ℝ => u * s ^ 2 / 2) (u * t) t := by
    have := (hsq.const_mul u).div_const 2
    convert this using 1
    ring
  have h3 : HasDerivAt (fun s : ℝ => u * s) u t := by simpa using hid.const_mul u
  refine ⟨?_, ?_⟩
  · have := (h1.const_add x.1).add h2
    simp only [flow]
    convert this using 1
  · have := h3.const_add x.2
    simp only [flow]
    convert this using 1

end LeanMPC.Examples.ContinuousDoubleIntegrator
