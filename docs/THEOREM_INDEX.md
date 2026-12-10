# Theorem index

Each row of this index gives an item of
[`MPC_Six_Theorems_Statements.md`](../MPC_Six_Theorems_Statements.md), the Lean declaration that
proves it, its file and the line of its `theorem` or `def` keyword. All declarations are in
namespace `MPC`, and file paths are relative to `LeanMPCTheorems/`. The full map kept during the
development, with notes on every Lean statement, is [`THEOREM_MAP.md`](THEOREM_MAP.md).

## Notation in the Lean development

- Plans of length `N` are tuples `Fin N → U`; the input `u 0` is applied first, and `Σ_{i<N}` is
  `∑ i : Fin N`.
- Costs of plans are real numbers. The values `V_N`, `V^r_N` and `V_T` are infima in `EReal`, so
  the value over an empty set is `⊤`. Profiles and onsets take values in `ℕ∞`.
- The hypothesis `N ≥ 1` is the instance `[NeZero N]` or the hypothesis `1 ≤ N`. In D0.8 and in
  3.6(c) the horizon is written `M + 1`.
- In Theorem 2 the horizon `N = a + b` is written `b + a`.
- A finite digraph problem is `MPC.Digraph.problem V E T` on a finite type `V`.
- The profile `β` of D1.2 is a map `ℕ → ℕ∞`; the notation `ρ = β − 1` is `MPC.rhoOf`.
- In Theorem 4, `Σ_N` is `SigmaCond` and `P_N` is `Pointwise`. A policy `π ∈ Π_N(x)` is a term
  of the inductive type `RobustProblem.Policy N x`, built from `leaf` and `node u σ`.
- In Theorem 6, durations are in `ℝ≥0`, the signals of all durations form one type with a
  duration map, and the rotation example ROT is defined on `ℂ` by its explicit flow.

## Common definitions and Lemma 0

| Item | Lean declaration | File | Line |
|---|---|---|---|
| D0.2, admissible plans in explicit form | `MPC.Problem.adm_iff_explicit` | Basic/Problem.lean | 175 |
| D0.2, cost in explicit form | `MPC.Problem.cost_eq_explicit` | Basic/Problem.lean | 187 |
| Lemma 0(a), admissibility | `MPC.Problem.adm_append_iff` | Basic/Lemma0.lean | 124 |
| Lemma 0(a), cost | `MPC.Problem.cost_append` | Basic/Lemma0.lean | 137 |
| Lemma 0(b) | `MPC.Problem.value_succ` | Basic/Lemma0.lean | 207 |
| Lemma 0(c), R_{b+1} ⊆ R_b | `MPC.Problem.reach_succ_subset` | Basic/Lemma0.lean | 231 |
| Lemma 0(c), characterisation of R_b | `MPC.Problem.mem_reach_iff` | Basic/Lemma0.lean | 239 |

## Theorem 1 — completeness of the horizon conditions

| Item | Lean declaration | File | Line |
|---|---|---|---|
| Lemma 1.1(1) | `MPC.rung_succ_right` | Ladder/Rungs.lean | 272 |
| Lemma 1.1(2) | `MPC.rung_shift` | Ladder/Rungs.lean | 276 |
| Lemma 1.1(3) | `MPC.trueRungs_isUpSet` | Ladder/Rungs.lean | 294 |
| Lemma 1.1(4), (N−1,N) ∈ 𝒯 ⇔ S_N | `MPC.rung_iff_shiftProp` | Ladder/Rungs.lean | 336 |
| Lemma 1.1(4), (0,N) ∈ 𝒯 ⇔ WTC_N | `MPC.rung_zero_iff_wtc` | Ladder/Rungs.lean | 371 |
| Lemma 1.1(4), (N,N) ∈ 𝒯 ⇔ ∀x, V_{N+1}(x) ≤ V_N(x) | `MPC.rung_diag_iff` | Ladder/Rungs.lean | 379 |
| Lemma 1.1(5), first part | `MPC.wtc_of_terminalLaw` | Ladder/Rungs.lean | 387 |
| Lemma 1.1(5), converse | `MPC.terminalLaw_of_wtc_of_attained` | Ladder/Rungs.lean | 400 |
| Lemma 1.1(5), U finite and nonempty | `MPC.terminalLaw_of_wtc_of_finite` | Ladder/Rungs.lean | 440 |
| 1.1(i), β(P) is admissible | `MPC.profile_admissible` | Ladder/Profiles.lean | 88 |
| 1.1(i), 𝒯(P) = U_{β(P)} | `MPC.trueRungs_eq_ofProfile` | Ladder/Profiles.lean | 98 |
| 1.1(ii) | `MPC.ofProfile_profileOf` | Ladder/Profiles.lean | 103 |
| 1.1(iii) | `MPC.profileOf_ofProfile` | Ladder/Profiles.lean | 129 |
| 1.2 | `MPC.realisation` | Ladder/Realisation.lean | 355 |
| 1.3 | `MPC.rung_implication_iff` | Ladder/Realisation.lean | 367 |
| 1.4(i), N_S ≤ N_T | `MPC.onsetS_le_onsetT` | Ladder/Onsets.lean | 145 |
| 1.4(i), N_S = 1 ⇔ N_T = 1 | `MPC.onsetS_eq_one_iff` | Ladder/Onsets.lean | 151 |
| 1.4(ii), S_N ⇔ N_S ≤ N | `MPC.shiftProp_iff_onsetS_le` | Ladder/Onsets.lean | 121 |
| 1.4(ii), WTC_N ⇔ N_T ≤ N | `MPC.wtc_iff_onsetT_le` | Ladder/Onsets.lean | 133 |
| 1.4(iii) | `MPC.onset_pair_realised` | Ladder/Realisation.lean | 389 |
| 1.4(iv) | `MPC.Digraph.wtc_iff_terminalLaw` | Ladder/Onsets.lean | 221 |
| 1.5(i), 𝒯(E1) | `MPC.E1.trueRungs` | Ladder/Onsets.lean | 405 |
| 1.5(i), N_S = 2 and N_T = ∞ | `MPC.E1.onsets` | Ladder/Onsets.lean | 410 |
| 1.5(ii) | `MPC.E1.no_terminalLaw` | Ladder/Onsets.lean | 428 |
| 1.5(iii) | `MPC.E1.feasibleSets` | Ladder/Onsets.lean | 441 |
| 1.5(iv) | `MPC.onsetS_of_unique` | Ladder/Onsets.lean | 460 |

## Theorem 2 — committed inputs

| Item | Lean declaration | File | Line |
|---|---|---|---|
| 2.1 | `MPC.committed_iff` | Committed.lean | 216 |
| 2.2, descent and the sum bound | `MPC.warm_descent` | Committed.lean | 234 |
| 2.2, summability and convergence | `MPC.warm_summable` | Committed.lean | 268 |
| 2.3 | `MPC.warm_exists` | Committed.lean | 316 |
| 2.3, V_{a+1} > −∞ if ℓ, V_f ≥ 0 or if U is finite | `MPC.value_bot_lt_of_nonneg`, `MPC.value_bot_lt_of_finite` | Committed.lean | 336, 342 |
| 2.4 | `MPC.committed_converse` | Committed.lean | 355 |
| 2.5, W_b ⊆ W_{b′} and B_{b′} ≤ B_b | `MPC.warmClass_antitone`, `MPC.warmValue_mono` | Committed.lean | 396, 404 |
| 2.5, Λ(N−b,b) ⇒ Λ(N−b′,b′) | `MPC.rung_committed_mono` | Committed.lean | 411 |
| 2.6 | `MPC.rep_one_iff`, `MPC.rep_full_iff` | Committed.lean | 420, 430 |

## Theorem 3 — reached terminal states

| Item | Lean declaration | File | Line |
|---|---|---|---|
| D3, CL(S) ⇔ some κ_f satisfies (4)–(6) on S | `MPC.cl_iff_exists_terminalLaw` | Terminal/Reached.lean | 225 |
| 3.1 | `MPC.reachedTerminal_eq` | Terminal/Reached.lean | 169 |
| 3.2 | `MPC.cl_imp_wtc`, `MPC.wtc_iff_inter_reach`, `MPC.wtc_iff_cl_inter_reach` | Terminal/Reached.lean | 185, 191, 196 |
| 3.2, attainment when U is finite | `MPC.gamma_attained_of_finite` | Terminal/Reached.lean | 215 |
| 3.3 | `MPC.wtcFamily_sUnion`, `MPC.clFamily_sUnion`, `MPC.largest_terminal_mono` | Terminal/Reached.lean | 248, 259, 270 |
| 3.4 | `MPC.noGain_of_attained` | Terminal/Reached.lean | 285 |
| 3.5 | `MPC.gapExample` | Terminal/Reached.lean | 321 |
| 3.6(a), R = (−∞,0] and X_f ∩ R = {0} | `MPC.Example1.reach_eq` | Terminal/Example1.lean | 160 |
| 3.6(a), X_N = [−√q_N, √q_N] | `MPC.Example1.feasible_eq` | Terminal/Example1.lean | 217 |
| 3.6(a), (q_N) is strictly increasing | `MPC.Example1.q_strictMono` | Terminal/Example1.lean | 225 |
| 3.6(a), q_N → q_∞, the unique positive root of q = 1/4 + q^{1/4} | `MPC.Example1.q_tendsto` | Terminal/Example1.lean | 230 |
| 3.6(a), ⋃_N X_N = (−√q_∞, √q_∞) | `MPC.Example1.iUnion_feasible` | Terminal/Example1.lean | 236 |
| 3.6(b), CL(ℝ) with κ_f ≡ 0, and W* = C* = ℝ | `MPC.Example1.classical` | Terminal/Example1.lean | 256 |
| 3.6(b), P[ℝ]: X_N = ℝ, V_N ≡ 0, the zero plan is the unique optimal plan | `MPC.Example1.zero_unique_optimal` | Terminal/Example1.lean | 286 |
| 3.6(c) | `MPC.Example1.closedLoop` | Terminal/Example1.lean | 396 |

## Theorem 4 — robust (min-max) MPC

| Item | Lean declaration | File | Line |
|---|---|---|---|
| D4, every policy has J > −∞ | `MPC.RobustProblem.Policy.bot_lt_J` | Robust/Policies.lean | 106 |
| 4.0 | `MPC.Robust.value_succ` | Robust/Policies.lean | 270 |
| 4.1 | `MPC.Robust.rs_iff_sigma` | Robust/MinMax.lean | 124 |
| 4.2, P_N ⇒ Σ_N | `MPC.Robust.pointwise_imp_sigma` | Robust/MinMax.lean | 181 |
| 4.2, singleton successor sets: Σ_N ⇔ P_N | `MPC.Robust.sigma_iff_pointwise_of_det` | Robust/MinMax.lean | 185 |
| 4.2, singleton successor sets: RS_N ⇔ S_N of the nominal problem | `MPC.Robust.rs_iff_shiftProp_of_det` | Robust/MinMax.lean | 197 |
| 4.2, finite problems with Σ_N and not P_N | `MPC.Controls.C4_1`, `MPC.Controls.C4_2` | Controls.lean | 166, 199 |
| 4.3, Σ_N ⇒ (∀x, V^r_{N+1}(x) ≤ V^r_N(x)) ⇒ Σ_{N+1} | `MPC.Robust.sigma_chain` | Robust/MinMax.lean | 211 |
| 4.3, RS_N ⇒ RS_{N+1} | `MPC.Robust.rs_succ` | Robust/MinMax.lean | 220 |
| 4.4(i) | `MPC.Robust.closedLoop_exists` | Robust/MinMax.lean | 228 |
| 4.4(ii) | `MPC.Robust.closedLoop_bound` | Robust/MinMax.lean | 269 |
| 4.4(iii) | `MPC.Robust.closedLoop_converse` | Robust/MinMax.lean | 320 |
| 4.5 | `MPC.Robust.sigma_iff_rsf` | Robust/MinMax.lean | 331 |

## Theorem 5 — exponential horizons and PSPACE

| Item | Lean declaration | File | Line |
|---|---|---|---|
| 5.1, RSF_N ⇒ RSF_{N+1} | `MPC.FinRobust.rsf_succ` | Robust/Finite.lean | 189 |
| 5.1, (∃N ≥ 1, RSF_N) ⇔ (X_N) is eventually constant | `MPC.FinRobust.rsf_iff_eventuallyConst` | Robust/Finite.lean | 193 |
| 5.1, N^r_S ≤ 2^n | `MPC.FinRobust.onset_le_two_pow` | Robust/Finite.lean | 211 |
| 5.2, X_N = enc(min(N, 2^k − 1)) | `MPC.Counter.orbit` | Robust/Counter.lean | 269 |
| 5.2, N^r_S(C_k) = 2^k | `MPC.Counter.onset` | Robust/Counter.lean | 279 |
| 5.3 | `MPC.FinRobust.cpre_iff_monotone` | Robust/Finite.lean | 222 |
| 5.4a | `MPC.FinRobust.decision_criterion` | Robust/Finite.lean | 246 |
| D5.3, every G has a DNF presentation (its minterms) | `MPC.DualRail.exists_presentation` | Robust/DualRail.lean | 119 |
| 5.4b, CPre(enc b) = enc(G b) | `MPC.DualRail.cpre_enc` | Robust/DualRail.lean | 152 |
| 5.4b, X_N = enc(G^N(b_0)) | `MPC.DualRail.orbit` | Robust/DualRail.lean | 166 |
| 5.4b, (∃N ≥ 1, RSF_N) ⇔ (G^N(b_0)) is eventually constant | `MPC.DualRail.rsf_iff` | Robust/DualRail.lean | 173 |
| 5.4c, Y_{N+1} = Pre_R(Y_N) | `MPC.Nominal.Y_succ` | Robust/Nominal.lean | 31 |
| 5.4c, Pre_R preserves arbitrary unions | `MPC.Nominal.preR_sUnion` | Robust/Nominal.lean | 45 |
| 5.4c, RSF_N ⇔ Y_{N−1} ⊆ Y_N | `MPC.Nominal.rsf_iff` | Robust/Nominal.lean | 61 |
| 5.5(a), N^r_S ≤ 2^m | `MPC.Nominal.onset_le_two_pow` | Robust/Nominal.lean | 78 |
| 5.5(b) | `MPC.Wielandt.onset` | Robust/Nominal.lean | 237 |

## Theorem 6 — sampled-data MPC

| Item | Lean declaration | File | Line |
|---|---|---|---|
| 6.0, V_{s+t} | `MPC.CT.value_add` | Sampled/System.lean | 130 |
| 6.0, R_{s+t} ⊆ R_t | `MPC.CT.reach_add_subset` | Sampled/System.lean | 151 |
| 6.0, Λ_δ(α,β) ⇒ Λ_δ(α+γ, β−γ) for 0 ≤ γ ≤ β | `MPC.CT.diag_shift` | Sampled/System.lean | 162 |
| 6.0, Λ_δ(α,β) ⇒ Λ_δ(α,β′) for β′ ≥ β | `MPC.CT.diag_mono` | Sampled/System.lean | 171 |
| 6.1 | `MPC.CT.sh_iff` | Sampled/Shift.lean | 26 |
| 6.2 | `MPC.CT.sh_mono` | Sampled/Shift.lean | 57 |
| 6.3 | `MPC.CT.sh_mul` | Sampled/Shift.lean | 66 |
| 6.4(a) | `MPC.Rot.sh_nat` | Sampled/Rotation.lean | 393 |
| 6.4(b) | `MPC.Rot.not_sh` | Sampled/Rotation.lean | 411 |
| 6.4(c) | `MPC.Rot.sh_iff` | Sampled/Rotation.lean | 497 |
| 6.5 | `MPC.CT.sh_of_terminal` | Sampled/Shift.lean | 99 |

## Worked examples

The examples C1.1–C6.1 of section 8 of the statements document, all in `Controls.lean`.

| Item | Lean declaration | File | Line |
|---|---|---|---|
| Example C1.1 | `MPC.Controls.C1_1` | Controls.lean | 223 |
| Example C1.2 | `MPC.Controls.C1_2` | Controls.lean | 282 |
| Example C1.3 | `MPC.Controls.C1_3` | Controls.lean | 348 |
| Example C1.4 | `MPC.Controls.C1_4` | Controls.lean | 388 |
| Example C2.1 | `MPC.Controls.C2_1` | Controls.lean | 399 |
| Example C3.1 | `MPC.Controls.C3_1` | Controls.lean | 31 |
| Example C3.2 | `MPC.Controls.C3_2` | Controls.lean | 423 |
| Example C4.1 | `MPC.Controls.C4_1` | Controls.lean | 166 |
| Example C4.2 | `MPC.Controls.C4_2` | Controls.lean | 199 |
| Example C5.1 | `MPC.Controls.C5_1` | Controls.lean | 445 |
| Example C5.2 | `MPC.Controls.C5_2` | Controls.lean | 454 |
| Example C5.3 | `MPC.Controls.C5_3` | Controls.lean | 488 |
| Example C6.1 | `MPC.Controls.C6_1` | Controls.lean | 503 |

## Definitions

| Item | Notation | Lean declaration | File | Line |
|---|---|---|---|---|
| D0.1 | P = (X, U, f, Z, ℓ, V_f, X_f) | `MPC.Problem` | Basic/Problem.lean | 30 |
| D0.2 | φ_N, admissibility, J_N | `MPC.Problem.finalState`, `MPC.Problem.Adm`, `MPC.Problem.cost` | Basic/Problem.lean | 49, 55, 60 |
| D0.2 | A_N(x), V_N(x), X_N | `MPC.Problem.admSet`, `MPC.Problem.value`, `MPC.Problem.feasible` | Basic/Problem.lean | 65, 69, 73 |
| D0.2 | prefix states s_i | `MPC.Problem.prefixState` | Basic/Problem.lean | 92 |
| D0.3 | R_b, R = R_1 | `MPC.Problem.reach`, `MPC.Problem.R` | Basic/Problem.lean | 79, 84 |
| Lemma 0(a) | admissible prefix; prefix cost | `MPC.Problem.Pre`, `MPC.Problem.prefixCost` | Basic/Lemma0.lean | 42, 46 |
| D0.4 | (4)–(6) at x; on S | `MPC.Problem.TerminalLawAt`, `MPC.Problem.TerminalLaw` | Basic/Properties.lean | 39, 44 |
| D0.5 | S_N | `MPC.Problem.ShiftProp` | Basic/Properties.lean | 52 |
| D0.6 | WTC_N | `MPC.Problem.WTC` | Basic/Properties.lean | 62 |
| D0.7 | feasibility-only problems; strong feasibility | `MPC.Problem.IsFeasibilityOnly`, `MPC.Problem.feasibilityOnly`, `MPC.Problem.StrongFeasible` | Basic/Properties.lean | 69, 74, 82 |
| D0.7 | digraph problem P(V,E,T) | `MPC.Digraph.problem` | Basic/Properties.lean | 199 |
| D0.8 | u⁺; closed-loop sequence | `MPC.Problem.shiftedPlan`, `MPC.Problem.IsClosedLoop` | Basic/Properties.lean | 130, 136 |
| D1.1 | Λ(a,b) | `MPC.Problem.Rung` | Ladder/Rungs.lean | 180 |
| D1.1 | Ω | `MPC.Omega` | Ladder/Rungs.lean | 97 |
| D1.1 | 𝒯(P) | `MPC.Problem.trueRungs` | Ladder/Rungs.lean | 184 |
| D1.1 | up-set; ↑p | `MPC.IsUpSet`, `MPC.principalUpSet` | Ladder/Rungs.lean | 101, 105 |
| D1.2 | β(P) | `MPC.Problem.profile` | Ladder/Rungs.lean | 188 |
| D1.2 | admissible β; U_β; β^U | `MPC.IsAdmissibleProfile`, `MPC.ofProfile`, `MPC.profileOf` | Ladder/Rungs.lean | 115, 119, 123 |
| D1.2 | ρ = β − 1 | `MPC.rhoOf` | Ladder/Rungs.lean | 128 |
| D1.3 | N_S, N_T | `MPC.Problem.onsetS`, `MPC.Problem.onsetT` | Ladder/Rungs.lean | 193, 197 |
| Lemma 1.1(5), D3 | the infimum is attained | `MPC.InfAttained` | Ladder/Rungs.lean | 73 |
| 1.5 | E1; its states; its edges | `MPC.E1.problem`, `MPC.E1.State`, `MPC.E1.edges`, `MPC.E1.E` | Ladder/Onsets.lean | 372, 352, 362, 366 |
| 1.2 | disjoint union of digraphs | `MPC.Digraph.unionE`, `MPC.Digraph.unionT` | Ladder/Realisation.lean | 68, 72 |
| 1.2 | path gadget | `MPC.Digraph.Gadget.Vtx`, `MPC.Digraph.Gadget.E`, `MPC.Digraph.Gadget.T` | Ladder/Realisation.lean | 124, 129, 139 |
| 1.2 | the 2-cycle | `MPC.Digraph.Cycle.E`, `MPC.Digraph.Cycle.T` | Ladder/Realisation.lean | 240, 244 |
| D2 | Rep_b(N) | `MPC.Problem.Rep` | Committed.lean | 84 |
| D2 | W_b(x,p), B_b(x,p) | `MPC.Problem.warmClass`, `MPC.Problem.warmValue` | Committed.lean | 91, 96 |
| D2 | b-warm ε-sequence | `MPC.Problem.IsWarmSeq` | Committed.lean | 102 |
| D3 | P[S] | `MPC.Problem.withTerminal` | Terminal/Reached.lean | 32 |
| D3 | Γ_S(y) | `MPC.Problem.Gamma` | Terminal/Reached.lean | 40 |
| D3 | WTC(S), CL(S) | `MPC.Problem.WTCSet`, `MPC.Problem.CL` | Terminal/Reached.lean | 44, 48 |
| D3 | 𝒲, 𝒞, W*, C* | `MPC.Problem.wtcFamily`, `MPC.Problem.clFamily`, `MPC.Problem.wStar`, `MPC.Problem.cStar` | Terminal/Reached.lean | 52, 56, 60, 64 |
| 3.5 | the one-state system | `MPC.GapExample.problem` | Terminal/Reached.lean | 310 |
| 3.6 | Example 1 | `MPC.Example1.problem` | Terminal/Example1.lean | 33 |
| 3.6 | q_N; q_∞ | `MPC.Example1.q`, `MPC.Example1.qInf` | Terminal/Example1.lean | 59, 96 |
| 3.6(c) | p_N | `MPC.Example1.pPlan` | Terminal/Example1.lean | 317 |
| D4 | robust problem | `MPC.RobustProblem` | Robust/Policies.lean | 32 |
| D4 | policies Π_N(x) | `MPC.RobustProblem.Policy` | Robust/Policies.lean | 55 |
| D4 | worst-case cost J; first input | `MPC.RobustProblem.Policy.J`, `MPC.RobustProblem.Policy.firstInput` | Robust/Policies.lean | 66, 71 |
| D4 | V^r_N, X^r_N | `MPC.RobustProblem.value`, `MPC.RobustProblem.feasible` | Robust/Policies.lean | 144, 148 |
| D4 | Succ(x,u), R^r | `MPC.RobustProblem.Succ`, `MPC.RobustProblem.Rr` | Robust/Policies.lean | 152, 156 |
| D4 | RS_N, Σ_N, P_N, RSF_N | `MPC.RobustProblem.RS`, `MPC.RobustProblem.SigmaCond`, `MPC.RobustProblem.Pointwise`, `MPC.RobustProblem.RSF` | Robust/Policies.lean | 162, 169, 175, 179 |
| 4.2 | nominal problem (X, U, g, Z, ℓ, V_f, X_f) | `MPC.RobustProblem.detProblem` | Robust/MinMax.lean | 39 |
| 4.4 | disturbance rule | `MPC.RobustProblem.IsDisturbanceRule` | Robust/Policies.lean | 184 |
| D5.1 | finite robust feasibility system | `MPC.FinRobust` | Robust/Finite.lean | 25 |
| D5.1 | CPre, X_N, RSF_N, N^r_S | `MPC.FinRobust.cpre`, `MPC.FinRobust.feas`, `MPC.FinRobust.RSF`, `MPC.FinRobust.onset` | Robust/Finite.lean | 79, 83, 87, 91 |
| D5.1, 5.4c | nominal; R; Y_N; Pre_R | `MPC.FinRobust.IsNominal`, `MPC.FinRobust.R`, `MPC.FinRobust.Y`, `MPC.FinRobust.preR` | Robust/Finite.lean | 95, 99, 103, 107 |
| D5.2 | enc; successor sets; C_k | `MPC.Counter.enc`, `MPC.Counter.succSets`, `MPC.Counter.system` | Robust/Counter.lean | 61, 71, 80 |
| D5.3 | terms; satisfaction; DNF presentation | `MPC.DualRail.Term`, `MPC.DualRail.Sat`, `MPC.DualRail.Presentation` | Robust/DualRail.lean | 27, 31, 37 |
| D5.3 | minterms; rails; enc; successor sets; DR | `MPC.DualRail.minterm`, `MPC.DualRail.rails`, `MPC.DualRail.enc`, `MPC.DualRail.succSets`, `MPC.DualRail.system` | Robust/DualRail.lean | 52, 56, 60, 65, 77 |
| 5.5(b) | W_n | `MPC.Wielandt.system` | Robust/Nominal.lean | 104 |
| D6.1 | abstract time-invariant control system | `MPC.CTSystem` | Sampled/System.lean | 27 |
| D6.2 | A_T(x), J_T, V_T, R_t | `MPC.CTSystem.admSet`, `MPC.CTSystem.J`, `MPC.CTSystem.value`, `MPC.CTSystem.reach` | Sampled/System.lean | 61, 65, 69, 73 |
| D6.3 | SH(T,δ); Λ_δ(α,β) | `MPC.CTSystem.SH`, `MPC.CTSystem.Diag` | Sampled/System.lean | 79, 85 |
| D6.4 | signals; concatenation | `MPC.Rot.Signal`, `MPC.Rot.app` | Sampled/Rotation.lean | 34, 53 |
| D6.4 | exp(2πiθ); flow; sector X_f | `MPC.Rot.e`, `MPC.Rot.flow`, `MPC.Rot.sector` | Sampled/Rotation.lean | 192, 270, 239 |
| D6.4 | costs (i), (ii); ROT(ε, a, cost) | `MPC.Rot.Cost`, `MPC.Rot.cost`, `MPC.Rot.system` | Sampled/Rotation.lean | 258, 265, 274 |
| D6.4 | T_c; D_ε | `MPC.Rot.Tc`, `MPC.Rot.D` | Sampled/Rotation.lean | 329, 333 |
| Example C1.2 | P({0,1,2,3}, E, {0,1}) | `MPC.Controls.C12.problem` | Controls.lean | 267 |
| Example C1.3 | P({0,1}, E, {0}) | `MPC.Controls.C13.problem` | Controls.lean | 317 |
| Example C1.4 | P({0,1,2,3}, E, {3}) | `MPC.Controls.C14.problem` | Controls.lean | 374 |
| Example C4.1 | the system E_R | `MPC.Controls.ER` | Controls.lean | 75 |
| Example C4.2 | the system of C4.2 | `MPC.Controls.ER2` | Controls.lean | 186 |
| Example C5.3 | the nominal 2-cycle | `MPC.Controls.C53.system` | Controls.lean | 467 |
