import LeanMPCTheorems

/-!
# Axiom audit

Collects the axioms used by every main result and worked example (and by the definitions and
auxiliary lemmas they rest on) and fails if any axiom other than `propext`, `Classical.choice`
and `Quot.sound` appears (in particular `sorryAx`).

Run from the project root with

    lake env lean scripts/Audit.lean

Check 2 (below) compares `docs/THEOREM_MAP.md` with the audit lists.
-/

open Lean Elab Command

/-- The main results and the worked examples, by item. -/
def auditEndpoints : Array Name := #[
  -- D0.2 explicit form
  ``MPC.Problem.adm_iff_explicit, ``MPC.Problem.cost_eq_explicit,
  -- Lemma 0(a)
  ``MPC.Problem.adm_append_iff, ``MPC.Problem.cost_append,
  -- Lemma 0(b)
  ``MPC.Problem.value_succ,
  -- Lemma 0(c)
  ``MPC.Problem.reach_succ_subset, ``MPC.Problem.mem_reach_iff,
  -- Lemma 1.1(1)–(3)
  ``MPC.rung_succ_right, ``MPC.rung_shift, ``MPC.trueRungs_isUpSet,
  -- Lemma 1.1(4)
  ``MPC.rung_iff_shiftProp, ``MPC.rung_zero_iff_wtc, ``MPC.rung_diag_iff,
  -- Lemma 1.1(5)
  ``MPC.wtc_of_terminalLaw, ``MPC.terminalLaw_of_wtc_of_attained,
  ``MPC.terminalLaw_of_wtc_of_finite,
  -- Theorem 1.1
  ``MPC.profile_admissible, ``MPC.trueRungs_eq_ofProfile, ``MPC.ofProfile_profileOf,
  ``MPC.profileOf_ofProfile,
  -- Theorem 1.4 (except (iii))
  ``MPC.onsetS_le_onsetT, ``MPC.onsetS_eq_one_iff, ``MPC.shiftProp_iff_onsetS_le,
  ``MPC.wtc_iff_onsetT_le, ``MPC.Digraph.wtc_iff_terminalLaw,
  -- Theorems 1.2, 1.3 and 1.4(iii)
  ``MPC.realisation, ``MPC.rung_implication_iff, ``MPC.onset_pair_realised,
  -- Theorem 1.5
  ``MPC.E1.trueRungs, ``MPC.E1.onsets, ``MPC.E1.no_terminalLaw, ``MPC.E1.feasibleSets,
  ``MPC.onsetS_of_unique,
  -- Theorem 2.1–2.2
  ``MPC.committed_iff, ``MPC.warm_descent, ``MPC.warm_summable,
  -- Theorem 2.3–2.4
  ``MPC.warm_exists, ``MPC.value_bot_lt_of_nonneg, ``MPC.value_bot_lt_of_finite,
  ``MPC.committed_converse,
  -- Theorem 2.5–2.6
  ``MPC.warmClass_antitone, ``MPC.warmValue_mono, ``MPC.rung_committed_mono,
  ``MPC.rep_one_iff, ``MPC.rep_full_iff,
  -- Theorem 3.1–3.2
  ``MPC.reachedTerminal_eq, ``MPC.cl_imp_wtc, ``MPC.wtc_iff_inter_reach,
  ``MPC.wtc_iff_cl_inter_reach, ``MPC.gamma_attained_of_finite,
  -- Theorem 3.3
  ``MPC.wtcFamily_sUnion, ``MPC.clFamily_sUnion, ``MPC.largest_terminal_mono,
  -- Theorem 3.4–3.5
  ``MPC.noGain_of_attained, ``MPC.gapExample,
  -- Theorem 3.6
  ``MPC.Example1.reach_eq, ``MPC.Example1.feasible_eq, ``MPC.Example1.q_strictMono,
  ``MPC.Example1.q_tendsto, ``MPC.Example1.iUnion_feasible, ``MPC.Example1.classical,
  ``MPC.Example1.zero_unique_optimal, ``MPC.Example1.closedLoop,
  -- D3, CL(S) and terminal laws
  ``MPC.cl_iff_exists_terminalLaw,
  -- D4 bound J > −∞; Lemma 4.0
  ``MPC.RobustProblem.Policy.bot_lt_J, ``MPC.Robust.value_succ,
  -- Theorem 4.1–4.3
  ``MPC.Robust.rs_iff_sigma, ``MPC.Robust.pointwise_imp_sigma,
  ``MPC.Robust.sigma_iff_pointwise_of_det, ``MPC.Robust.rs_iff_shiftProp_of_det,
  ``MPC.Robust.sigma_chain, ``MPC.Robust.rs_succ,
  -- Theorem 4.4–4.5
  ``MPC.Robust.closedLoop_exists, ``MPC.Robust.closedLoop_bound,
  ``MPC.Robust.closedLoop_converse, ``MPC.Robust.sigma_iff_rsf,
  -- Theorem 5.1–5.3, 5.4a
  ``MPC.FinRobust.rsf_succ, ``MPC.FinRobust.rsf_iff_eventuallyConst,
  ``MPC.FinRobust.onset_le_two_pow, ``MPC.Counter.orbit, ``MPC.Counter.onset,
  ``MPC.FinRobust.cpre_iff_monotone, ``MPC.FinRobust.decision_criterion,
  -- D5.3 (presentations), Theorem 5.4b
  ``MPC.DualRail.exists_presentation, ``MPC.DualRail.cpre_enc, ``MPC.DualRail.orbit,
  ``MPC.DualRail.rsf_iff,
  -- Theorem 5.4c, 5.5(a)–(b)
  ``MPC.Nominal.Y_succ, ``MPC.Nominal.preR_sUnion, ``MPC.Nominal.rsf_iff,
  ``MPC.Nominal.onset_le_two_pow, ``MPC.Wielandt.onset,
  -- Theorem 6.0
  ``MPC.CT.value_add, ``MPC.CT.reach_add_subset, ``MPC.CT.diag_shift, ``MPC.CT.diag_mono,
  -- Theorems 6.1–6.3, 6.5
  ``MPC.CT.sh_iff, ``MPC.CT.sh_mono, ``MPC.CT.sh_mul, ``MPC.CT.sh_of_terminal,
  -- Theorem 6.4
  ``MPC.Rot.sh_nat, ``MPC.Rot.not_sh, ``MPC.Rot.sh_iff,
  -- Worked examples
  ``MPC.Controls.C1_1, ``MPC.Controls.C1_2, ``MPC.Controls.C1_3, ``MPC.Controls.C1_4,
  ``MPC.Controls.C2_1, ``MPC.Controls.C3_1, ``MPC.Controls.C3_2, ``MPC.Controls.C4_1,
  ``MPC.Controls.C4_2, ``MPC.Controls.C5_1, ``MPC.Controls.C5_2, ``MPC.Controls.C5_3,
  ``MPC.Controls.C6_1]

/-- Definitions and auxiliary lemmas. -/
def auditSupport : Array Name := #[
  -- D0.1–D0.3
  ``MPC.Problem, ``MPC.Problem.finalState, ``MPC.Problem.Adm, ``MPC.Problem.cost,
  ``MPC.Problem.admSet, ``MPC.Problem.value, ``MPC.Problem.feasible, ``MPC.Problem.reach,
  ``MPC.Problem.R, ``MPC.Problem.prefixState,
  -- prefix states (D0.2)
  ``MPC.Problem.prefixState_zero, ``MPC.Problem.prefixState_succ_of_lt,
  ``MPC.Problem.mem_feasible_iff, ``MPC.Problem.feasibilityOnly_eq_self,
  -- Lemma 0 auxiliaries
  ``MPC.Problem.Pre, ``MPC.Problem.prefixCost, ``MPC.Problem.cost_append_eq,
  ``MPC.ereal_coe_add_iInf, ``MPC.Problem.finalState_eq_prefixState,
  ``MPC.Problem.adm_iff_pre, ``MPC.Problem.cost_eq_prefixCost,
  -- D0.4–D0.8
  ``MPC.Problem.TerminalLawAt, ``MPC.Problem.TerminalLaw, ``MPC.Problem.ShiftProp,
  ``MPC.Problem.WTC, ``MPC.Problem.IsFeasibilityOnly, ``MPC.Problem.feasibilityOnly,
  ``MPC.Problem.StrongFeasible, ``MPC.Digraph.problem, ``MPC.Problem.shiftedPlan,
  ``MPC.Problem.IsClosedLoop,
  -- lemmas for D0.7–D0.8
  ``MPC.Problem.strongFeasible_iff, ``MPC.Digraph.adm_iff_walk,
  ``MPC.Problem.shiftedPlan_mem_admSet_iff, ``MPC.Problem.cost_shiftedPlan,
  ``MPC.Problem.shiftedPlan_of_terminalLawAt, ``MPC.neZero_iff_one_le,
  -- D1.1–D1.3
  ``MPC.Problem.Rung, ``MPC.Omega, ``MPC.Problem.trueRungs, ``MPC.IsUpSet,
  ``MPC.principalUpSet, ``MPC.Problem.profile, ``MPC.IsAdmissibleProfile, ``MPC.ofProfile,
  ``MPC.profileOf, ``MPC.rhoOf, ``MPC.Problem.onsetS, ``MPC.Problem.onsetT,
  -- D1.2: the notation ρ
  ``MPC.rhoOf_eq_neg_one_iff, ``MPC.rhoOf_add_one, ``MPC.rhoOf_injective,
  -- attained infima, and the counterexample for Lemma 1.1(5) without `Nonempty (X → U)`
  ``MPC.InfAttained, ``MPC.infAttained_iff, ``MPC.infAttained_of_finite,
  ``MPC.attained_of_wtc_of_finite,
  ``MPC.terminalLaw_of_wtc_of_attained_needs_maps,
  -- D2 and the warm-class decomposition
  ``MPC.Problem.Rep, ``MPC.Problem.warmClass, ``MPC.Problem.warmValue,
  ``MPC.Problem.IsWarmSeq, ``MPC.Problem.mem_warmClass_iff_of_le, ``MPC.Problem.rep_iff_of_le,
  ``MPC.Problem.rep_iff_warmValue_le, ``MPC.Problem.warmClass_append,
  ``MPC.Problem.warmValue_append,
  -- D3, its remark, and the counterexample for the remark without `Nonempty (X → U)`
  ``MPC.Problem.withTerminal, ``MPC.Problem.Gamma, ``MPC.Problem.WTCSet, ``MPC.Problem.CL,
  ``MPC.Problem.wtcFamily, ``MPC.Problem.clFamily, ``MPC.Problem.wStar, ``MPC.Problem.cStar,
  ``MPC.GapExample.problem, ``MPC.cl_iff_exists_terminalLaw_needs_maps,
  -- D4 definitions
  ``MPC.RobustProblem, ``MPC.RobustProblem.Policy, ``MPC.RobustProblem.Policy.J,
  ``MPC.RobustProblem.Policy.firstInput, ``MPC.RobustProblem.value, ``MPC.RobustProblem.feasible,
  ``MPC.RobustProblem.Succ, ``MPC.RobustProblem.Rr, ``MPC.RobustProblem.RS,
  ``MPC.RobustProblem.SigmaCond, ``MPC.RobustProblem.Pointwise, ``MPC.RobustProblem.RSF,
  ``MPC.RobustProblem.IsDisturbanceRule, ``MPC.RobustProblem.detProblem,
  -- defining equations of `J` and of the first input (D4)
  ``MPC.RobustProblem.Policy.J_leaf, ``MPC.RobustProblem.Policy.J_node,
  ``MPC.RobustProblem.Policy.firstInput_node,
  -- D4: the form "π = node u σ" and basic lemmas
  ``MPC.RobustProblem.rs_succ_iff, ``MPC.RobustProblem.Policy.exists_eq_node,
  ``MPC.RobustProblem.Policy.firstInput_mem, ``MPC.RobustProblem.Policy.J_nonneg,
  ``MPC.RobustProblem.Policy.J_eq_zero, ``MPC.RobustProblem.exists_family_lt,
  ``MPC.RobustProblem.value_zero_of_mem, ``MPC.RobustProblem.value_zero_of_notMem,
  ``MPC.RobustProblem.value_eq_top_of_notMem, ``MPC.RobustProblem.value_det,
  ``MPC.RobustProblem.Rr_det, ``MPC.RobustProblem.iSup_of_det,
  ``MPC.ereal_le_of_forall_real_gt, ``MPC.ereal_le_coe_add_of_forall_gt,
  ``MPC.ereal_coe_sub_add, ``MPC.ereal_sub_add_le_sub_add,
  -- systems and value tables of examples C4.1 and C4.2
  ``MPC.Controls.ER, ``MPC.Controls.ER2, ``MPC.Controls.ERState, ``MPC.Controls.ER2State,
  ``MPC.Controls.value_succ_unit_bool,
  ``MPC.Controls.ER_value_zero, ``MPC.Controls.ER_value_one, ``MPC.Controls.ER_value_two,
  ``MPC.Controls.ER_sigma_one,
  -- Theorem 1.1: profiles as minima (D1.2) and the profile of a principal up-set
  ``MPC.Problem.profile_le_iff, ``MPC.Problem.profile_eq_top_iff, ``MPC.profileOf_le_iff,
  ``MPC.profileOf_eq_top_iff, ``MPC.IsAdmissibleProfile.le_sub,
  ``MPC.profile_eq_profileOf_trueRungs, ``MPC.profileOf_principalUpSet,
  -- Theorem 1.4: onsets as minima (D1.3), monotonicity, feasibility-only problems
  ``MPC.onsetS_le, ``MPC.le_onsetS, ``MPC.onsetT_le, ``MPC.le_onsetT, ``MPC.shiftProp_mono,
  ``MPC.wtc_mono, ``MPC.shiftProp_of_wtc, ``MPC.onsetS_eq_of, ``MPC.onsetS_eq_top_of,
  ``MPC.onsetT_eq_of, ``MPC.onsetT_eq_top_of, ``MPC.onsets_of_trueRungs_eq_principal,
  ``MPC.trueRungs_eq_principal_of, ``MPC.Problem.mem_feasible_succ_iff,
  ``MPC.Problem.value_eq_zero_of_isFeasibilityOnly, ``MPC.Problem.rung_iff_of_isFeasibilityOnly,
  -- finite digraphs: rungs, and feasible/reach sets as `Finset`s (used with `decide`)
  ``MPC.Digraph.rung_iff, ``MPC.Digraph.stepF, ``MPC.Digraph.stepR, ``MPC.Digraph.iterF,
  ``MPC.Digraph.iterR, ``MPC.Digraph.feasible_eq_iterF, ``MPC.Digraph.reach_eq_iterR,
  ``MPC.Digraph.rung_iff_finset, ``MPC.Digraph.rung_iff_le_add,
  -- Theorem 1.5: the system E1
  ``MPC.exists_forall_eq_iff_nonempty_unique,
  ``MPC.E1.State, ``MPC.E1.edges, ``MPC.E1.E, ``MPC.E1.problem, ``MPC.E1.rung_iff,
  -- systems of examples C1.2–C1.4
  ``MPC.Controls.C12.problem, ``MPC.Controls.C12.E, ``MPC.Controls.C12.edges,
  ``MPC.Controls.C12.rung_iff, ``MPC.Controls.C13.problem, ``MPC.Controls.C13.E,
  ``MPC.Controls.C13.edges, ``MPC.Controls.C13.not_rung, ``MPC.Controls.C14.problem,
  ``MPC.Controls.C14.E, ``MPC.Controls.C14.edges, ``MPC.Controls.C14.rung_iff,
  ``MPC.Controls.profile_onsets_of_principal,
  -- Theorems 1.2–1.4(iii): disjoint unions, the path gadget, the 2-cycle
  ``MPC.trueRungs_eq_ofProfile_of, ``MPC.exists_digraph_rung_iff,
  ``MPC.Digraph.mem_feasible_of_loop, ``MPC.Digraph.mem_reach_of_loop,
  ``MPC.Digraph.mem_feasible_succ_of_loop, ``MPC.Digraph.Cycle.mem_reach,
  ``MPC.Digraph.unionE, ``MPC.Digraph.unionT, ``MPC.Digraph.union_mem_feasible,
  ``MPC.Digraph.union_mem_reach, ``MPC.Digraph.union_rung_iff,
  ``MPC.Digraph.Gadget.Vtx, ``MPC.Digraph.Gadget.E, ``MPC.Digraph.Gadget.T,
  ``MPC.Digraph.Gadget.v_mem_feasible, ``MPC.Digraph.Gadget.v_mem_reach,
  ``MPC.Digraph.Gadget.rung_iff, ``MPC.Digraph.Cycle.E, ``MPC.Digraph.Cycle.T,
  ``MPC.Digraph.Cycle.mem_feasible, ``MPC.Digraph.Cycle.not_rung,
  -- Theorem 3.6: the system, `q_N`, `q_∞`, `p_N` and auxiliary lemmas
  ``MPC.Example1.problem, ``MPC.Example1.q, ``MPC.Example1.qInf, ``MPC.Example1.pPlan,
  ``MPC.Example1.q_one, ``MPC.Example1.q_succ, ``MPC.Example1.q_lt_succ, ``MPC.Example1.q_le_two,
  ``MPC.Example1.q_lt_qInf, ``MPC.Example1.qInf_pos, ``MPC.Example1.qInf_fixed,
  ``MPC.Example1.fixed_unique, ``MPC.Example1.mem_feasible_iff_sq, ``MPC.Example1.cost_eq_sum,
  ``MPC.Example1.adm_seq, ``MPC.Example1.shiftedPlan_pPlan,
  -- D5.1–D5.3 and auxiliary lemmas for Theorem 5
  ``MPC.FinRobust, ``MPC.FinRobust.cpre, ``MPC.FinRobust.feas, ``MPC.FinRobust.RSF,
  ``MPC.FinRobust.onset, ``MPC.FinRobust.IsNominal, ``MPC.FinRobust.R, ``MPC.FinRobust.Y,
  ``MPC.FinRobust.preR, ``MPC.exists_iterate_eq_iterate_succ, ``MPC.FinRobust.feas_zero,
  ``MPC.FinRobust.feas_succ, ``MPC.FinRobust.cpre_mono, ``MPC.FinRobust.cpre_empty,
  ``MPC.FinRobust.mem_R, ``MPC.FinRobust.onset_le, ``MPC.FinRobust.le_onset,
  ``MPC.FinRobust.rsf_of_subset, ``MPC.FinRobust.feas_subset_succ_of_rsf,
  ``MPC.FinRobust.feas_stable, ``MPC.FinRobust.eventuallyConst_of_rsf,
  ``MPC.Counter.enc, ``MPC.Counter.succSets, ``MPC.Counter.system, ``MPC.Counter.testBit_succ_eq,
  ``MPC.Counter.mem_enc, ``MPC.Counter.all_ones_iff, ``MPC.Counter.cpre_enc,
  ``MPC.DualRail.Term, ``MPC.DualRail.Sat, ``MPC.DualRail.Presentation, ``MPC.DualRail.minterm,
  ``MPC.DualRail.rails, ``MPC.DualRail.enc, ``MPC.DualRail.system, ``MPC.DualRail.mem_enc,
  ``MPC.DualRail.rails_subset_enc, ``MPC.DualRail.enc_injective, ``MPC.DualRail.sat_minterm,
  ``MPC.Wielandt.system, ``MPC.Wielandt.mem_semigroup_of_ge, ``MPC.Wielandt.not_mem_semigroup,
  ``MPC.Wielandt.mem_feas, ``MPC.Wielandt.not_rsf, ``MPC.Controls.C53.system,
  -- D6.1–D6.4 and auxiliary lemmas for Theorem 6
  ``MPC.CTSystem, ``MPC.CTSystem.admSet, ``MPC.CTSystem.J, ``MPC.CTSystem.value,
  ``MPC.CTSystem.reach, ``MPC.CTSystem.SH, ``MPC.CTSystem.Diag, ``MPC.CTSystem.value_le_J,
  ``MPC.CTSystem.J_app, ``MPC.CTSystem.app_mem_admSet, ``MPC.CTSystem.exists_split,
  ``MPC.CTSystem.value_le_value_of, ``MPC.CTSystem.value_eq_top, ``MPC.CT.reach_anti,
  ``MPC.Rot.Signal, ``MPC.Rot.app, ``MPC.Rot.e, ``MPC.Rot.flow, ``MPC.Rot.sector, ``MPC.Rot.Cost,
  ``MPC.Rot.cost, ``MPC.Rot.system, ``MPC.Rot.Tc, ``MPC.Rot.D, ``MPC.Rot.app_u,
  ``MPC.Rot.integral_app, ``MPC.Rot.integral_sq_app, ``MPC.Rot.Signal.abs_integral_le,
  ``MPC.Rot.e_add, ``MPC.Rot.e_int, ``MPC.Rot.e_eq_e, ``MPC.Rot.polar, ``MPC.Rot.mem_sector_of,
  ``MPC.Rot.mem_sector_unit, ``MPC.Rot.exists_signal, ``MPC.Rot.exists_zero_signal,
  ``MPC.Rot.reach_univ, ``MPC.Rot.mem_D_iff,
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
  ``MPC.Problem.value_withTerminal_anti, ``MPC.Problem.admSet_withTerminal_inter,
  ``MPC.Problem.gamma_inter_reach, ``MPC.Problem.reach_withTerminal, ``MPC.DualRail.succSets,
  -- claims inside definitions
  ``MPC.Problem.shiftedPlan_castSucc, ``MPC.Problem.shiftedPlan_last]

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

/-! ## Check 2: every declaration named in `docs/THEOREM_MAP.md` is audited

`docs/THEOREM_MAP.md` is parsed as Markdown code spans over the whole file: a run of `k`
backticks opens a span, which the next run of exactly `k` backticks closes (spans may cross line
breaks; an unclosed run fails the check). Every identifier-like word inside a span is read
(maximal runs of identifier characters and dots, starting with a letter or a dot; a leading
`MPC.` or `.` is dropped). A word names every declaration of the library's own modules whose full
name ends with its components (`rung_iff` names `MPC.E1.rung_iff`, `MPC.Digraph.rung_iff`, …);
constructors, recursors, structure projections, auxiliary and internal declarations and
instances are not counted.

The check fails if
* a named declaration is missing from `auditEndpoints ++ auditSupport`;
* a word names no library declaration and is not in the allowlist `scripts/map_allowlist.txt`
  (notation of the spec and names of Lean and Mathlib), or is `MPC.`-qualified;
* a declaration is listed twice in the audit lists. -/

/-- The contents of the Markdown code spans of `text`, or the offset of an unclosed backtick run. -/
def codeSpans (text : String) : Except Nat (Array String) := Id.run do
  let cs := text.toList.toArray
  let runAt (i : Nat) : Nat := Id.run do
    let mut k := 0
    while i + k < cs.size && cs[i + k]! == '`' do
      k := k + 1
    return k
  let mut out := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '`' then
      let k := runAt i
      let start := i + k
      let mut j := start
      let mut close : Option Nat := none
      while j < cs.size && close.isNone do
        if cs[j]! == '`' then
          let l := runAt j
          if l == k then close := some j else j := j + l
        else
          j := j + 1
      match close with
      | some e =>
        out := out.push (String.ofList (cs.extract start e).toList)
        i := e + k
      | none => return .error i
    else
      i := i + 1
  return .ok out

/-- The identifier-like words of a code span. -/
def spanWords (span : String) : Array String := Id.run do
  let mut out := #[]
  let mut cur := ""
  for c in span.toList ++ [' '] do
    if Lean.isIdRest c || c == '.' then
      cur := cur.push c
    else
      if !cur.isEmpty then
        let t := if cur.endsWith "." then (cur.dropEnd 1).toString else cur
        let body := if t.startsWith "." then (t.drop 1).toString else t
        if !body.isEmpty && Lean.isIdFirst body.front then
          out := out.push t
      cur := ""
  return out

/-- The components of a word, without a leading `MPC.` or `.`. -/
def tokenComponents (t : String) : List String :=
  let t := if t.startsWith "." then (t.drop 1).toString else t
  let t := if t.startsWith "MPC." then (t.drop 4).toString else t
  (t.splitOn ".").filter (· ≠ "")

run_cmd do
  let env ← getEnv
  let audited := auditEndpoints ++ auditSupport
  let auditedSet : NameSet := audited.foldl (·.insert ·) {}
  if auditedSet.size ≠ audited.size then
    throwError m!"map check FAILED: the audit lists contain duplicates \
      ({audited.size} entries, {auditedSet.size} distinct)"
  -- the library's own declarations
  let mut lib : Array (Name × List String) := #[]
  for i in [0:env.header.moduleNames.size] do
    if (`LeanMPCTheorems).isPrefixOf env.header.moduleNames[i]! then
      for n in env.header.moduleData[i]!.constNames do
        let skip := n.isInternal || isAuxRecursor env n || isNoConfusion env n ||
          (env.isProjectionFn n) || Lean.Meta.isInstanceCore env n ||
          (match env.find? n with
            | some (.ctorInfo _) | some (.recInfo _) => true
            | _ => false)
        unless skip do
          lib := lib.push (n, n.components.map toString)
  -- the allowlist
  let allowText ← IO.FS.readFile "scripts/map_allowlist.txt"
  let allow : Std.HashSet String := (allowText.splitOn "\n").foldl (init := {}) fun acc line =>
    let l := line.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then acc else acc.insert l
  let text ← IO.FS.readFile "docs/THEOREM_MAP.md"
  let spans ← match codeSpans text with
    | .ok sp => pure sp
    | .error off => throwError m!"map check FAILED: unclosed backtick run at offset {off}"
  let mut words : Nat := 0
  let mut named : NameSet := {}
  let mut unknown : Std.HashSet String := {}
  for sp in spans do
    for t in spanWords sp do
      words := words + 1
      let comps := tokenComponents t
      let mut found := false
      for (n, ncomps) in lib do
        if comps.isSuffixOf ncomps then
          named := named.insert n
          found := true
      unless found do
        if t.startsWith "MPC." || !allow.contains t then
          unknown := unknown.insert t
  let missing := named.toArray.filter (!auditedSet.contains ·)
  unless missing.isEmpty do
    throwError m!"map check FAILED: {missing.size} declarations named in THEOREM_MAP are not \
      audited:\n{MessageData.joinSep (missing.toList.map toMessageData) "\n"}"
  unless unknown.isEmpty do
    let us := unknown.toArray.qsort (· < ·)
    throwError m!"map check FAILED: {us.size} names in THEOREM_MAP are neither library \
      declarations nor in scripts/map_allowlist.txt:\n{String.intercalate "\n" us.toList}"
  logInfo m!"map check passed: {spans.size} code spans and {words} identifier words in \
    THEOREM_MAP name {named.size} library declarations ({lib.size} in the library), all of them \
    audited; every other word is in the allowlist ({allow.size} entries); no declaration is \
    listed twice"
