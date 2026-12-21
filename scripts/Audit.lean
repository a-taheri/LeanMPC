import LeanMPCTheorems

/-!
# Axiom audit

Collects the axioms used by every main result and worked example (and by the definitions and
auxiliary lemmas they rest on) and fails if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears (in particular `sorryAx`).

Run from the project root with

    lake env lean scripts/Audit.lean
-/

open Lean Elab Command

/-- The main results and the worked examples, by item. -/
def auditEndpoints : Array Name := #[
  -- explicit forms of admissibility and cost
  ``MPC.Problem.adm_iff_explicit, ``MPC.Problem.cost_eq_explicit,
  -- splitting
  ``MPC.Problem.adm_append_iff,
  -- Bellman equation
  ``MPC.Problem.value_succ,
  -- reach sets
  ``MPC.Problem.reach_succ_subset, ``MPC.Problem.mem_reach_iff,
  -- Lemma 1(a)
  ``MPC.rung_succ_right, ``MPC.rung_shift, ``MPC.trueRungs_isUpSet,
  -- Lemma 1(b)
  ``MPC.rung_iff_shiftProp, ``MPC.rung_zero_iff_wtc, ``MPC.rung_diag_iff,
  -- Lemma 1(c)
  ``MPC.wtc_of_terminalLaw, ``MPC.terminalLaw_of_wtc_of_attained,
  ``MPC.terminalLaw_of_wtc_of_finite,
  -- Theorem 1(a)
  ``MPC.profile_admissible, ``MPC.trueRungs_eq_ofProfile, ``MPC.ofProfile_profileOf,
  ``MPC.profileOf_ofProfile,
  -- Theorem 1(d)
  ``MPC.onsetS_le_onsetT, ``MPC.onsetS_eq_one_iff, ``MPC.shiftProp_iff_onsetS_le,
  ``MPC.wtc_iff_onsetT_le, ``MPC.Digraph.wtc_iff_terminalLaw,
  -- Theorem 1(b), (c) and (d)
  ``MPC.realisation, ``MPC.rung_implication_iff, ``MPC.onset_pair_realised,
  -- Theorem 1(e)
  ``MPC.E1.trueRungs, ``MPC.E1.onsets, ``MPC.E1.no_terminalLaw, ``MPC.E1.feasibleSets,
  ``MPC.onsetS_of_unique,
  -- Theorem 2(a) and (b)
  ``MPC.committed_iff, ``MPC.warm_descent, ``MPC.warm_summable,
  -- Theorem 2(c) and (d)
  ``MPC.warm_exists, ``MPC.value_bot_lt_of_nonneg, ``MPC.value_bot_lt_of_finite,
  ``MPC.committed_converse,
  -- Theorem 2(e)
  ``MPC.rung_committed_mono,
  ``MPC.rep_one_iff, ``MPC.rep_full_iff,
  -- the system of Example 1
  ``MPC.Example1.reach_eq, ``MPC.Example1.feasible_eq,
  -- CL(S) and terminal laws
  ``MPC.cl_iff_exists_terminalLaw,
  -- worked examples
  ``MPC.Controls.C1_2,
  ``MPC.Controls.C2_1, ``MPC.Controls.C3_2,
  -- Theorem 3 and Section 5
  ``MPC.shiftProp_iff_value_le, ``MPC.value_succ_le_of_value_le,
  ``MPC.value_succ_le_of_shiftProp, ``MPC.value_one_le_iff_wtc,
  ``MPC.wtc_one_iff_forall_shiftProp, ``MPC.value_mono_of_terminalLaw,
  ``MPC.value_le_Vf_of_terminalLaw, ``MPC.strongFeasible_iff_reach,
  ``MPC.feasible_mono_iff_controlInvariant, ``MPC.fourState,
  -- Example 1
  ``MPC.Example1.f_one_notMem, ``MPC.Example1.classical_fails, ``MPC.Example1.wtc_one,
  ``MPC.Example1.shiftProp_Icc,
  ``MPC.Example1.shift_zero_margin, ``MPC.Example1.feasible_one_eq,
  ``MPC.Example1.feasible_two_eq, ``MPC.Example1.feasible_one_subset_two,
  ``MPC.Example1.three_quarters,
  -- Fig. 1
  ``MPC.Fig1.profileOf_zero, ``MPC.Fig1.profileOf_one, ``MPC.Fig1.profileOf_ge_two, ``MPC.fig1]

/-- Definitions and auxiliary lemmas. -/
def auditSupport : Array Name := #[
  -- problems, plans, costs, values, reach sets
  ``MPC.Problem, ``MPC.Problem.finalState, ``MPC.Problem.Adm, ``MPC.Problem.cost,
  ``MPC.Problem.admSet, ``MPC.Problem.value, ``MPC.Problem.feasible, ``MPC.Problem.reach,
  ``MPC.Problem.R, ``MPC.Problem.prefixState,
  -- prefix states
  ``MPC.Problem.prefixState_zero, ``MPC.Problem.prefixState_succ_of_lt,
  ``MPC.Problem.mem_feasible_iff,
  -- splitting, auxiliary lemmas
  ``MPC.Problem.Pre, ``MPC.Problem.prefixCost, ``MPC.Problem.cost_append_eq,
  ``MPC.ereal_coe_add_iInf, ``MPC.Problem.finalState_eq_prefixState,
  ``MPC.Problem.adm_iff_pre, ``MPC.Problem.cost_eq_prefixCost,
  -- terminal laws, S_N, WTC_N, special classes, closed loop
  ``MPC.Problem.TerminalLawAt, ``MPC.Problem.TerminalLaw, ``MPC.Problem.ShiftProp,
  ``MPC.Problem.WTC, ``MPC.Problem.IsFeasibilityOnly, ``MPC.Problem.feasibilityOnly,
  ``MPC.Problem.StrongFeasible, ``MPC.Digraph.problem, ``MPC.Problem.shiftedPlan,
  -- lemmas on special classes and closed loops
  ``MPC.Digraph.adm_iff_walk,
  ``MPC.Problem.shiftedPlan_mem_admSet_iff, ``MPC.Problem.cost_shiftedPlan,
  ``MPC.Problem.shiftedPlan_of_terminalLawAt,
  -- horizon conditions, profiles, onsets
  ``MPC.Problem.Rung, ``MPC.Omega, ``MPC.Problem.trueRungs, ``MPC.IsUpSet,
  ``MPC.principalUpSet, ``MPC.Problem.profile, ``MPC.IsAdmissibleProfile, ``MPC.ofProfile,
  ``MPC.profileOf, ``MPC.Problem.onsetS, ``MPC.Problem.onsetT,
  -- attained infima, and the counterexample for Lemma 1(c) without `Nonempty (X → U)`
  ``MPC.InfAttained, ``MPC.infAttained_iff, ``MPC.infAttained_of_finite,
  ``MPC.attained_of_wtc_of_finite,
  ``MPC.terminalLaw_of_wtc_of_attained_needs_maps,
  -- committed inputs and the warm-class decomposition
  ``MPC.Problem.Rep, ``MPC.Problem.warmClass, ``MPC.Problem.warmValue,
  ``MPC.Problem.IsWarmSeq,
  ``MPC.Problem.rep_iff_warmValue_le, ``MPC.Problem.warmClass_append,
  ``MPC.Problem.warmValue_append,
  -- reached terminal sets, and the counterexample without `Nonempty (X → U)`
  ``MPC.Problem.withTerminal, ``MPC.Problem.CL,
  ``MPC.cl_iff_exists_terminalLaw_needs_maps,
  -- Theorem 1(a): profiles as minima and the profile of a principal up-set
  ``MPC.Problem.profile_le_iff, ``MPC.profileOf_le_iff,
  ``MPC.profileOf_eq_top_iff, ``MPC.IsAdmissibleProfile.le_sub,
  ``MPC.profile_eq_profileOf_trueRungs, ``MPC.profileOf_principalUpSet,
  -- Theorem 1(d): onsets as minima, monotonicity, feasibility-only problems
  ``MPC.onsetS_le, ``MPC.le_onsetS, ``MPC.onsetT_le, ``MPC.le_onsetT, ``MPC.shiftProp_mono,
  ``MPC.wtc_mono, ``MPC.shiftProp_of_wtc, ``MPC.onsetS_eq_of, ``MPC.onsetS_eq_top_of,
  ``MPC.onsetT_eq_of, ``MPC.onsetT_eq_top_of, ``MPC.onsets_of_trueRungs_eq_principal,
  ``MPC.trueRungs_eq_principal_of, ``MPC.Problem.mem_feasible_succ_iff,
  ``MPC.Problem.value_eq_zero_of_isFeasibilityOnly, ``MPC.Problem.rung_iff_of_isFeasibilityOnly,
  -- finite digraphs: horizon conditions, and feasible/reach sets as `Finset`s (used with `decide`)
  ``MPC.Digraph.rung_iff, ``MPC.Digraph.stepF, ``MPC.Digraph.stepR, ``MPC.Digraph.iterF,
  ``MPC.Digraph.iterR, ``MPC.Digraph.feasible_eq_iterF, ``MPC.Digraph.reach_eq_iterR,
  ``MPC.Digraph.rung_iff_finset, ``MPC.Digraph.rung_iff_le_add,
  -- Theorem 1(e): the system E1
  ``MPC.E1.State, ``MPC.E1.edges, ``MPC.E1.E, ``MPC.E1.problem, ``MPC.E1.rung_iff,
  -- systems of `Controls.C1_2`–`Controls.C1_4`
  ``MPC.Controls.C12.problem, ``MPC.Controls.C12.E, ``MPC.Controls.C12.edges,
  ``MPC.Controls.C12.rung_iff,
  ``MPC.Controls.profile_onsets_of_principal,
  -- Theorem 1(b)–(d): disjoint unions, the path gadget, the 2-cycle
  ``MPC.trueRungs_eq_ofProfile_of, ``MPC.exists_digraph_rung_iff,
  ``MPC.Digraph.mem_feasible_of_loop, ``MPC.Digraph.mem_reach_of_loop,
  ``MPC.Digraph.mem_feasible_succ_of_loop, ``MPC.Digraph.Cycle.mem_reach,
  ``MPC.Digraph.unionE, ``MPC.Digraph.unionT, ``MPC.Digraph.union_mem_feasible,
  ``MPC.Digraph.union_mem_reach, ``MPC.Digraph.union_rung_iff,
  ``MPC.Digraph.Gadget.Vtx, ``MPC.Digraph.Gadget.E, ``MPC.Digraph.Gadget.T,
  ``MPC.Digraph.Gadget.v_mem_feasible, ``MPC.Digraph.Gadget.v_mem_reach,
  ``MPC.Digraph.Gadget.rung_iff, ``MPC.Digraph.Cycle.E, ``MPC.Digraph.Cycle.T,
  ``MPC.Digraph.Cycle.mem_feasible, ``MPC.Digraph.Cycle.not_rung,
  -- the system of Example 1, `q_N`, `q_∞`, `p_N` and auxiliary lemmas
  ``MPC.Example1.problem, ``MPC.Example1.q,
  ``MPC.Example1.q_one, ``MPC.Example1.q_succ,
  ``MPC.Example1.mem_feasible_iff_sq,
  -- further auxiliary lemmas
  ``MPC.Problem.finalState_append, ``MPC.Problem.pre_append_iff, ``MPC.Problem.prefixCost_append,
  ``MPC.Problem.prefixState_snoc, ``MPC.Problem.finalState_snoc, ``MPC.Problem.pre_snoc_iff,
  ``MPC.Problem.adm_snoc_iff, ``MPC.Problem.prefixCost_snoc, ``MPC.Problem.cost_snoc,
  ``MPC.Problem.coe_add_value, ``MPC.ereal_le_of_forall_pos_le_add,
  ``MPC.ereal_coe_add_le_coe_add_iff, ``MPC.exists_lt_of_biInf_lt, ``MPC.biInf_le_coe_iff,
  ``MPC.Problem.reach_antitone, ``MPC.Problem.finalState_mem_reach,
  ``MPC.Problem.value_zero_of_mem, ``MPC.Problem.value_zero_of_notMem, ``MPC.Problem.cost_nonneg,
  ``MPC.Problem.pre_succ_iff, ``MPC.Problem.prefixCost_succ, ``MPC.rung_mono_right,
  ``MPC.rung_shift_iter, ``MPC.rung_one_iff_shiftProp, ``MPC.rung_zero_iff_wtc',
  ``MPC.warmPlan, ``MPC.Problem.warmValue_le_iff, ``MPC.exists_warm_step,
  ``MPC.Problem.warmSeqOf, ``MPC.Problem.mem_admSet_withTerminal,
  ``MPC.Problem.reach_withTerminal,
  -- every horizon, Example 1 and Fig. 1
  ``MPC.Problem.reach_feasibilityOnly,
  ``MPC.Problem.admSet_feasibilityOnly, ``MPC.Problem.feasible_feasibilityOnly,
  ``MPC.Example1.sqrt_half, ``MPC.Example1.q_two, ``MPC.Fig1.upSet, ``MPC.Fig1.upSet_isUpSet]

run_cmd do
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut failures : Array MessageData := #[]
  for n in auditEndpoints ++ auditSupport do
    let axs ← collectAxioms n
    let bad := axs.filter fun a => !allowed.contains a
    if bad.isEmpty then
      logInfo m!"ok  {n}: {axs.toList}"
    else
      failures := failures.push m!"{n}: forbidden axioms {bad.toList}"
  unless failures.isEmpty do
    throwError m!"axiom audit FAILED:\n{MessageData.joinSep failures.toList "\n"}"
  logInfo m!"axiom audit passed: {auditEndpoints.size} endpoints and \
    {auditSupport.size} supporting declarations use only propext, Classical.choice, Quot.sound"
