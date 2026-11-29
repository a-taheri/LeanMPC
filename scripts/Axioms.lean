import LeanMPC

/-!
Prints the axioms on which the main theorems depend. Run from the library folder:

    lake env lean scripts/Axioms.lean

Every line of the output must list only `propext`, `Classical.choice` and `Quot.sound`.
-/

open LeanMPC LeanMPC.Problem

-- Theorem 1
#print axioms Run.admissible
#print axioms Run.constraint
#print axioms Run.mem_feasible
#print axioms Run.cost_step
#print axioms Run.sum_stage_le
#print axioms Run.tsum_stage_le
#print axioms Run.tendsto_of_le_stage
#print axioms Run.summable_stage
#print axioms Run.tendsto_stage
#print axioms exists_run
#print axioms exists_run_admissible
#print axioms Xf_subset_feasible
#print axioms Run.sum_stage_le_of_const
#print axioms ShiftProperty.value_next_le

-- Corollary 1
#print axioms value_next_le
#print axioms value_decrease
#print axioms feasible_subset_succ
#print axioms value_succ_le

-- Theorem 2
#print axioms shiftProperty_succ
#print axioms shiftProperty_one_iff
#print axioms terminalCondition_iff_forall
#print axioms TerminalLaw.terminalCondition
#print axioms invariantOnReach_iff_forall

-- Theorem 3
#print axioms LQ.Certificate.terminalLaw
#print axioms LQ.Certificate.exists_violation
#print axioms LQ.Certificate.level_maximal
#print axioms LQ.Certificate.isGreatest_level
#print axioms LQ.Certificate.tendsto_zero
#print axioms quad_sum_le
#print axioms LQ.terminalLaw_of_vertices

-- Examples
#print axioms Examples.UncertainDoubleIntegrator.terminalLaw_polytope
#print axioms Examples.UncertainDoubleIntegrator.closed_loop
#print axioms Examples.DoubleIntegrator.closed_loop
#print axioms Examples.DoubleIntegrator.level_maximal
#print axioms Examples.DoubleIntegrator.level_isGreatest
#print axioms Examples.TwoMass.level_isGreatest
#print axioms Examples.DoubleIntegrator.tendsto_zero
#print axioms Examples.TwoMass.closed_loop
#print axioms Examples.TwoMass.level_maximal
#print axioms Examples.TwoMass.tendsto_zero
#print axioms Examples.ScalarNonlinear.closed_loop
#print axioms Examples.HorizonGap.horizon_gap
