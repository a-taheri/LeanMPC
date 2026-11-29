import LeanMPC.ContinuousTimeRun
import LeanMPC.Examples.ContinuousDoubleIntegrator
import LeanMPC.Examples.ContinuousDoubleIntegratorODE

open LeanMPC

#print axioms SampledData.traj_mem
#print axioms SampledData.traj_sample
#print axioms SampledData.traj_tendsto
#print axioms SampledData.traj_mem_of_run
#print axioms SampledData.traj_tendsto_of_run
#print axioms LeanMPC.Examples.ContinuousDoubleIntegrator.sampled_constraints_not_enough
#print axioms LeanMPC.Examples.ContinuousDoubleIntegrator.terminalLaw
#print axioms LeanMPC.Examples.ContinuousDoubleIntegrator.closed_loop_continuous
#print axioms LeanMPC.Examples.ContinuousDoubleIntegrator.closed_loop_tendsto
#print axioms LeanMPC.Examples.ContinuousDoubleIntegrator.flow_hasDerivAt
