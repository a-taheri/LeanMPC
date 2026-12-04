import LeanMPC.NonDeterministic
import LeanMPC.Stochastic
import LeanMPC.Chain
import LeanMPC.StochasticExpected
import LeanMPC.ChanceConstraint
import LeanMPC.Examples.UncertainRobust
import LeanMPC.Examples.AdditiveDisturbance
import LeanMPC.Examples.ExpectedCost
import LeanMPC.Examples.ChanceConstraint

/-!
Prints the axioms on which the theorems on non-deterministic and stochastic systems depend. Run
from the library folder:

    lake env lean scripts/AxiomsNonDet.lean

Every line of the output must list only `propext`, `Classical.choice` and `Quot.sound`.
-/

open LeanMPC

-- Non-deterministic systems
#print axioms NDProblem.Run.admissible
#print axioms NDProblem.Run.constraint
#print axioms NDProblem.Run.costLe
#print axioms NDProblem.Run.sum_stage_le
#print axioms NDProblem.Run.summable_stage
#print axioms NDProblem.Run.tendsto_stage
#print axioms NDProblem.Run.tendsto_of_le_stage
#print axioms NDProblem.Run.costLe_slack
#print axioms NDProblem.Run.sum_stage_le_slack
#print axioms NDProblem.Run.frequently_stage_le_slack
#print axioms NDProblem.exists_traj
#print axioms NDProblem.costLe_iff
#print axioms NDProblem.admissible_iff
#print axioms NDProblem.exists_run
#print axioms NDProblem.exists_plan_of_mem_Xf
#print axioms NDProblem.exists_run_admissible
#print axioms NDProblem.admissible_ofProblem
#print axioms NDProblem.costLe_ofProblem
#print axioms NDProblem.terminalLaw_ofProblem

-- Stochastic systems
#print axioms StochProblem.Run.ae_run
#print axioms StochProblem.Run.ae_admissible
#print axioms StochProblem.Run.ae_constraint
#print axioms StochProblem.Run.ae_tendsto_stage
#print axioms StochProblem.Run.ae_tendsto_of_le_stage
#print axioms StochProblem.Run.ae_sum_stage_le_slack
#print axioms StochProblem.Run.ae_frequently_stage_le_slack
#print axioms StochProblem.exists_run

-- Examples
#print axioms Examples.UncertainRobust.succ_nonempty
#print axioms Examples.UncertainRobust.ndTerminalLaw
#print axioms Examples.UncertainRobust.closed_loop
#print axioms Examples.UncertainRobust.tendsto_zero
#print axioms Examples.UncertainRobust.ae_constraint
#print axioms Examples.UncertainRobust.ae_tendsto_zero

#print axioms Examples.AdditiveDisturbance.terminalSet
#print axioms Examples.AdditiveDisturbance.practicalLaw
#print axioms Examples.AdditiveDisturbance.closed_loop
#print axioms Examples.AdditiveDisturbance.sum_stage_le
#print axioms Examples.AdditiveDisturbance.frequently_stage_le
#print axioms Examples.AdditiveDisturbance.ae_sum_stage_le
#print axioms Examples.AdditiveDisturbance.ae_constraint

-- Expected cost
#print axioms Chain.lintegral_next
#print axioms Chain.drift_step
#print axioms Chain.Drift.sum_le_add
#print axioms Chain.Drift.sum_le
#print axioms Chain.Drift.tsum_le
#print axioms Chain.Drift.ae_tsum_lt_top
#print axioms Chain.Drift.ae_tendsto_zero
#print axioms Chain.indepFun_of_adapted
#print axioms Chain.past_le
#print axioms Chain.indepFun_of_past
#print axioms StochProblem.expCost_append_le
#print axioms StochProblem.ExpRun.ae_admissible
#print axioms StochProblem.ExpRun.ae_constraint
#print axioms StochProblem.ExpRun.drift
#print axioms StochProblem.ExpRun.sum_stage_le
#print axioms StochProblem.ExpRun.ae_tendsto_stage

#print axioms Examples.ExpectedCost.lintegral_ν
#print axioms Examples.ExpectedCost.ae_mem
#print axioms Examples.ExpectedCost.expTerminalLaw
#print axioms Examples.ExpectedCost.sum_stage_le
#print axioms Examples.ExpectedCost.measurable_expCost
#print axioms Examples.ExpectedCost.terminal_loop_sum_le

-- Chance constraints
#print axioms LQ.tighten_loosen
#print axioms LQ.TubeLoop.error_zero
#print axioms LQ.TubeLoop.error_succ
#print axioms LQ.TubeLoop.constraint_eq
#print axioms LQ.chance_constraint_of_prs
#print axioms LQ.nominal_constraint
#print axioms LQ.nominal_step
#print axioms LQ.lyap_of_psd
#print axioms LQ.measurable_dotProduct
#print axioms LQ.error_measurable_past
#print axioms LQ.second_moment
#print axioms LQ.prs_of_second_moment
#print axioms LQ.chance_constraint
#print axioms LQ.chance_constraint_of_run

#print axioms Examples.ChanceConstraint.tighten_original
#print axioms Examples.ChanceConstraint.original_b
#print axioms Examples.ChanceConstraint.posΘ
#print axioms Examples.ChanceConstraint.lyap
#print axioms Examples.ChanceConstraint.prs
#print axioms Examples.ChanceConstraint.chance_constraint
#print axioms Examples.ChanceConstraint.chance_constraint_events
#print axioms Examples.ChanceConstraint.exists_noise
#print axioms Examples.ChanceConstraint.zero_run
#print axioms Examples.ChanceConstraint.tubeLoop
#print axioms Examples.ChanceConstraint.gaussian_example
