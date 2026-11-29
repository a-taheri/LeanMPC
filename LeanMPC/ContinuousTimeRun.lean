import LeanMPC.ClosedLoop
import LeanMPC.ContinuousTime
import LeanMPC.Examples.ContinuousDoubleIntegrator

/-!
# Continuous-time guarantees of closed loops (`Run`)

This file connects `ContinuousTime.lean` and the example `ContinuousDoubleIntegrator.lean` to the
closed-loop theorems of `ClosedLoop.lean`. It is the only file of the continuous-time extension
that uses `Run`; it is written for the version of the library in which `Run` has the tolerances
`ε`. In a version without tolerances, only the proofs of `traj_mem_of_run` and
`traj_tendsto_of_run` change: the hypotheses `hadm` and `hstage` of the theorems `traj_mem` and
`traj_tendsto` are the statements that the closed-loop theorems provide.
-/

namespace LeanMPC

namespace SampledData

variable {X U : Type*} (S : SampledData X U)

variable {κ : X → U} {ε : ℕ → ℝ} {x : ℕ → X} {a : ℕ → U} {r : ℕ → List U}

/-- Closed loops of the library (`Run`) of the sampled problem satisfy the continuous-time
constraints at every time. -/
theorem traj_mem_of_run (hκ : S.problem.TerminalLaw κ) (hrun : S.problem.Run κ ε x a r)
    (h0 : S.problem.Admissible (x 0) (a 0 :: r 0)) {t : ℝ} (ht : 0 ≤ t) :
    S.traj x a t ∈ S.Xc ∧ S.input a t ∈ S.Uc :=
  S.traj_mem (hrun.admissible hκ h0) ht

/-- Closed loops of the library (`Run`) of the sampled problem converge in continuous time when
the tolerances are nonnegative and summable. -/
theorem traj_tendsto_of_run (hκ : S.problem.TerminalLaw κ) (hrun : S.problem.Run κ ε x a r)
    (h0 : S.problem.Admissible (x 0) (a 0 :: r 0)) (hℓ : ∀ x u, 0 ≤ S.ℓ x u)
    (hV : ∀ x, 0 ≤ S.Vf x) (hε0 : ∀ k, 0 ≤ ε k) (hε : Summable ε)
    {σ : X → ℝ} (hσ : ∀ x, 0 ≤ σ x) {L : ℝ}
    (hL : ∀ (x : X) (u : U), (x, u) ∈ S.problem.Z → ∀ s : ℝ, 0 ≤ s → s ≤ S.δ →
      σ (S.sys.φ s x u) ≤ L * S.ℓ x u) :
    Filter.Tendsto (fun t => σ (S.traj x a t)) Filter.atTop (nhds 0) :=
  S.traj_tendsto (hrun.admissible hκ h0) (hrun.tendsto_stage hκ h0 hℓ hV hε0 hε) hσ hL

end SampledData

end LeanMPC

namespace LeanMPC.Examples.ContinuousDoubleIntegrator

open LeanMPC

variable {ε : ℕ → ℝ} {x : ℕ → ℝ × ℝ} {a : ℕ → ℝ} {r : ℕ → List ℝ}

/-- **Constraints at every time.** Every closed-loop sequence of the sampled problem with an
admissible first plan satisfies `|p(t)| ≤ 5`, `|ν(t)| ≤ 5` and `|u(t)| ≤ 1` at every time
`t ≥ 0`. -/
theorem closed_loop_continuous (hrun : data.problem.Run κ ε x a r)
    (h0 : data.problem.Admissible (x 0) (a 0 :: r 0)) {t : ℝ} (ht : 0 ≤ t) :
    |(data.traj x a t).1| ≤ 5 ∧ |(data.traj x a t).2| ≤ 5 ∧ |data.input a t| ≤ 1 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := data.traj_mem_of_run terminalLaw hrun h0 ht
  exact ⟨h1, h2, h3⟩

/-- **Convergence in continuous time.** For nonnegative summable tolerances,
`p(t)² + ν(t)² → 0` as `t → ∞`. -/
theorem closed_loop_tendsto (hrun : data.problem.Run κ ε x a r)
    (h0 : data.problem.Admissible (x 0) (a 0 :: r 0)) (hε0 : ∀ k, 0 ≤ ε k)
    (hε : Summable ε) :
    Filter.Tendsto (fun t => (data.traj x a t).1 ^ 2 + (data.traj x a t).2 ^ 2)
      Filter.atTop (nhds 0) :=
  data.traj_tendsto_of_run (σ := fun y => y.1 ^ 2 + y.2 ^ 2) (L := 5) terminalLaw hrun h0
    (fun y u => by simp only [data]; positivity) Vf_nonneg hε0 hε
    (fun y => by positivity) (fun y u _ s hs0 hs1 => sigma_le y u s hs0 hs1)

end LeanMPC.Examples.ContinuousDoubleIntegrator
