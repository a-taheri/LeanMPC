# Theorem map

Specification: `MPC_Six_Theorems_Lean_Spec.md`, **spec 2026-12-10, revision 7**. All declarations
live in namespace `MPC`. File paths are relative to `LeanMPCTheorems/`; line numbers refer to the
line of the `def`/`theorem`/`structure` keyword.

## Status

Milestone plan of spec §13 (revision 7):

| Milestone | Content | Controls | Status |
|---|---|---|---|
| M1 | D0, Lemma 0, explicit form of D0.2, D0.4–D0.8 | — | done |
| M2 | D1, Lemma 1.1; Theorem 2; Theorems 3.1–3.5 | C3.1 | done (reviewed: `docs/REVIEW_M1_M2.md`) |
| M3 | Theorem 4 | C4.1, C4.2 | done (reviewed: `docs/REVIEW_M3.md`) |
| M4 | Theorem 1.1; Theorems 1.4 and 1.5 except 1.4(iii) | C1.1–C1.4, C2.1 | done (reviewed: `docs/REVIEW_M4.md`) |
| M5 | Theorems 1.2 and 1.3; Theorem 1.4(iii) | — | done (reviewed: `docs/REVIEW_M5.md`) |
| M6 | Theorem 3.6 | C3.2 | done (reviewed: `docs/REVIEW_M6.md`) |
| M7 | Theorem 5; presentations of D5.3 | C5.1–C5.3 | done (reviewed: `docs/REVIEW_M7.md`) |
| M8 | Theorem 6 | C6.1 | done (reviewed: `docs/REVIEW_M8.md`) |
| M9 | final check of all controls; audit, THEOREM_MAP, VALIDATION | all | done (reviewed: `docs/REVIEW_M9.md`); see `docs/VALIDATION.md` |

## Spec amendments

During M2, two statements of the spec turned out to be false in a degenerate case. Revision 2 of
the spec amended both by adding the hypothesis `Nonempty (X → U)`. The Lean statements match the
amended text exactly. After M9, a check of the companion documents found a third statement, the
cited bound 5.5(c), false as written; revision 7 added its hypothesis. The counterexamples below
are the reason for the amendments; they show that the hypotheses cannot be dropped.

| # | Spec item (revision 2) | Problem with the original text | Counterexample |
|---|---|---|---|
| A-1 | Lemma 1.1(5), converse | If `X ≠ ∅` but `U = ∅`, there is no map `κ_f : X → U` at all. When moreover `X_f ∩ R_N = ∅` (always the case for `N ≥ 1`, since `Z = ∅`), `WTC_N` and the attainment hypothesis hold vacuously, so "some `κ_f` satisfies (4)–(6) on `X_f ∩ R_N`" is false. | `terminalLaw_of_wtc_of_attained_needs_maps` (`X = Unit`, `U = Empty`, `X_f = ∅`, `N = 0`), Ladder/Rungs.lean:448 |
| A-2 | D3 remark "CL(S) ⇔ some `κ_f` satisfies (4)–(6) on `S` for `P[S]`" | Same case with `S = ∅`: `CL(∅)` holds but no `κ_f` exists. | `cl_iff_exists_terminalLaw_needs_maps`, Terminal/Reached.lean:241 |
| A-3 | 5.5(c) (revision 6: "For nominal systems N^r_S ≤ (n−1)² + 2"); found 2026-12-10 | A nominal system in which no `RSF_N` holds has `N^r_S = ∞`, so the bound fails. The same gap was in the companion document `MPC_Six_Theorems_with_Proofs.md`, Theorem 5(5) (both the bound `2^m` and the cited bound), and in 5.5(c) of `MPC_Six_Theorems_Statements.md`; the proofs there already assumed the hypothesis. Resolution: spec revision 7 states 5.5(c) for nominal systems with `N^r_S < ∞`, and both companion documents carry the hypotheses ("if RSF_N holds for some N" for `2^m`, `N^r_S < ∞` for the cited bound). 5.5(c) is not a Lean target, so no Lean statement changes; 5.5(a), `Nominal.onset_le_two_pow`, always had the hypothesis. | `MPC.Controls.C5_3`, Controls.lean:488: the nominal 2-cycle (`n = m = 2`) has no `RSF_N` for any `N ≥ 1`, so `N^r_S = ∞ > 3 = (n−1)² + 2` and `∞ > 4 = 2^m` |

## Endpoints (spec §11)

All endpoint names are the defaults of spec §11.

### M1

| Item | Declaration | File | Line | Prover's note |
|---|---|---|---|---|
| D0.2 explicit form (admissibility) | `MPC.Problem.adm_iff_explicit` | Basic/Problem.lean | 175 | exact |
| D0.2 explicit form (cost) | `MPC.Problem.cost_eq_explicit` | Basic/Problem.lean | 187 | exact |
| Lemma 0(a), admissibility | `MPC.Problem.adm_append_iff` | Basic/Lemma0.lean | 124 | exact |
| Lemma 0(a), cost | `MPC.Problem.cost_append` | Basic/Lemma0.lean | 137 | exact, including the hypothesis "in that case" (note 5) |
| Lemma 0(b) | `MPC.Problem.value_succ` | Basic/Lemma0.lean | 207 | exact |
| Lemma 0(c), monotonicity | `MPC.Problem.reach_succ_subset` | Basic/Lemma0.lean | 231 | exact |
| Lemma 0(c), characterisation | `MPC.Problem.mem_reach_iff` | Basic/Lemma0.lean | 239 | exact |

### M2

| Item | Declaration | File | Line | Prover's note |
|---|---|---|---|---|
| Lemma 1.1(1) | `MPC.rung_succ_right` | Ladder/Rungs.lean | 272 | exact |
| Lemma 1.1(2) | `MPC.rung_shift` | Ladder/Rungs.lean | 276 | exact |
| Lemma 1.1(3) | `MPC.trueRungs_isUpSet` | Ladder/Rungs.lean | 294 | exact |
| Lemma 1.1(4), `(N−1,N) ∈ 𝒯 ⇔ S_N` | `MPC.rung_iff_shiftProp` | Ladder/Rungs.lean | 336 | exact (`N ≥ 1` is `[NeZero N]`, note 1) |
| Lemma 1.1(4), `(0,N) ∈ 𝒯 ⇔ WTC_N` | `MPC.rung_zero_iff_wtc` | Ladder/Rungs.lean | 371 | exact |
| Lemma 1.1(4), `(N,N) ∈ 𝒯 ⇔ ∀x, V_{N+1}(x) ≤ V_N(x)` | `MPC.rung_diag_iff` | Ladder/Rungs.lean | 379 | exact |
| Lemma 1.1(5), first part | `MPC.wtc_of_terminalLaw` | Ladder/Rungs.lean | 387 | exact |
| Lemma 1.1(5), converse | `MPC.terminalLaw_of_wtc_of_attained` | Ladder/Rungs.lean | 400 | exact (spec amended in revision 2, A-1) |
| Lemma 1.1(5), finite nonempty `U` | `MPC.terminalLaw_of_wtc_of_finite` | Ladder/Rungs.lean | 440 | exact (`[Finite U] [Nonempty U]`) |
| 2.1 | `MPC.committed_iff` | Committed.lean | 216 | exact (horizon `b + a`, `b ≥ 1` is `[NeZero b]`) |
| 2.2, descent and sum bound | `MPC.warm_descent` | Committed.lean | 234 | exact |
| 2.2, summability and convergence | `MPC.warm_summable` | Committed.lean | 268 | exact |
| 2.3 | `MPC.warm_exists` | Committed.lean | 316 | exact |
| 2.3, remark (`ℓ ≥ 0`, `V_f ≥ 0`; `U` finite) | `MPC.value_bot_lt_of_nonneg`, `MPC.value_bot_lt_of_finite` | Committed.lean | 336, 342 | stronger: proves `V_N(s) > −∞` for every `N` and every `s`; step: specialise `N := a + 1` and `s` to the elements of `R_b` (note 46) |
| 2.4 | `MPC.committed_converse` | Committed.lean | 355 | exact |
| 2.5, `W_b ⊆ W_{b′}`, `B_{b′} ≤ B_b` | `MPC.warmClass_antitone`, `MPC.warmValue_mono` | Committed.lean | 396, 404 | exact (note 16) |
| 2.5, `Λ(N−b,b) ⇒ Λ(N−b′,b′)` | `MPC.rung_committed_mono` | Committed.lean | 411 | exact |
| 2.6 | `MPC.rep_one_iff`, `MPC.rep_full_iff` | Committed.lean | 420, 430 | exact (`N ≥ 1` is `[NeZero N]`) |
| 3.1 | `MPC.reachedTerminal_eq` | Terminal/Reached.lean | 169 | exact |
| 3.2 | `MPC.cl_imp_wtc`, `MPC.wtc_iff_inter_reach`, `MPC.wtc_iff_cl_inter_reach` | Terminal/Reached.lean | 185, 191, 196 | exact |
| 3.2, "in particular when U is finite" | `MPC.gamma_attained_of_finite` | Terminal/Reached.lean | 215 | stronger: for every `y`, not only `y ∈ S ∩ R`; step: specialise `y` to the elements of `S ∩ R` (note 46) |
| 3.3 | `MPC.wtcFamily_sUnion`, `MPC.clFamily_sUnion`, `MPC.largest_terminal_mono` | Terminal/Reached.lean | 248, 259, 270 | exact |
| 3.4 | `MPC.noGain_of_attained` | Terminal/Reached.lean | 285 | exact |
| 3.5 | `MPC.gapExample` | Terminal/Reached.lean | 321 | exact |
| D3 remark (amended, A-2) | `MPC.cl_iff_exists_terminalLaw` | Terminal/Reached.lean | 225 | exact (spec amended in revision 2) |
| Control C3.1 | `MPC.Controls.C3_1` | Controls.lean | 31 | exact |

### M3

| Item | Declaration | File | Line | Prover's note |
|---|---|---|---|---|
| D4, "every policy has `J > −∞`" | `MPC.RobustProblem.Policy.bot_lt_J` | Robust/Policies.lean | 106 | exact |
| 4.0 (robust Bellman) | `MPC.Robust.value_succ` | Robust/Policies.lean | 270 | exact |
| 4.1 | `MPC.Robust.rs_iff_sigma` | Robust/MinMax.lean | 124 | exact (`N ≥ 1` is `[NeZero N]`, note 19) |
| 4.2, `P_N ⇒ Σ_N` | `MPC.Robust.pointwise_imp_sigma` | Robust/MinMax.lean | 181 | exact |
| 4.2, deterministic case: `Σ_N ⇔ P_N` | `MPC.Robust.sigma_iff_pointwise_of_det` | Robust/MinMax.lean | 185 | exact (note 24) |
| 4.2, deterministic case: `RS_N ⇔ S_N(P_g)` | `MPC.Robust.rs_iff_shiftProp_of_det` | Robust/MinMax.lean | 197 | exact (`P_g` = `detProblem g`) |
| 4.2, "in general `Σ_N` does not imply `P_N`" | `MPC.Controls.C4_1`, `MPC.Controls.C4_2` | Controls.lean | 166, 199 | witnessed by the controls, as the spec says |
| 4.3, `Σ_N ⇒ (∀x, V^r_{N+1} ≤ V^r_N) ⇒ Σ_{N+1}` | `MPC.Robust.sigma_chain` | Robust/MinMax.lean | 211 | exact (both implications, note 25) |
| 4.3, `RS_N ⇒ RS_{N+1}` | `MPC.Robust.rs_succ` | Robust/MinMax.lean | 220 | exact |
| 4.4(i) | `MPC.Robust.closedLoop_exists` | Robust/MinMax.lean | 228 | exact (revision 3 text; note 21) |
| 4.4(ii) | `MPC.Robust.closedLoop_bound` | Robust/MinMax.lean | 269 | exact (revision 3 text, with `J(π_0) < ⊤`; note 22) |
| 4.4(iii) | `MPC.Robust.closedLoop_converse` | Robust/MinMax.lean | 320 | exact (note 20) |
| 4.5 | `MPC.Robust.sigma_iff_rsf` | Robust/MinMax.lean | 331 | exact |
| Control C4.1 | `MPC.Controls.C4_1` | Controls.lean | 166 | exact (note 27) |
| Control C4.2 | `MPC.Controls.C4_2` | Controls.lean | 199 | exact (note 27) |

### M4

| Item | Declaration | File | Line | Prover's note |
|---|---|---|---|---|
| 1.1(i), `β(P)` admissible | `MPC.profile_admissible` | Ladder/Profiles.lean | 88 | exact |
| 1.1(i), `𝒯(P) = U_{β(P)}` | `MPC.trueRungs_eq_ofProfile` | Ladder/Profiles.lean | 98 | exact |
| 1.1(ii) | `MPC.ofProfile_profileOf` | Ladder/Profiles.lean | 103 | exact (conjunction) |
| 1.1(iii) | `MPC.profileOf_ofProfile` | Ladder/Profiles.lean | 129 | exact (conjunction) |
| 1.4(i), `N_S ≤ N_T` | `MPC.onsetS_le_onsetT` | Ladder/Onsets.lean | 145 | exact |
| 1.4(i), `N_S = 1 ⇔ N_T = 1` | `MPC.onsetS_eq_one_iff` | Ladder/Onsets.lean | 151 | exact |
| 1.4(ii), `S_N ⇔ N_S ≤ N` | `MPC.shiftProp_iff_onsetS_le` | Ladder/Onsets.lean | 121 | exact (`N ≥ 1` is `[NeZero N]`, note 28) |
| 1.4(ii), `WTC_N ⇔ N_T ≤ N` | `MPC.wtc_iff_onsetT_le` | Ladder/Onsets.lean | 133 | exact (`N ≥ 1` is `1 ≤ N`, note 28) |
| 1.4(iii) | `MPC.onset_pair_realised` | Ladder/Realisation.lean | 389 | proved in M5; see the M5 table |
| 1.4(iv) | `MPC.Digraph.wtc_iff_terminalLaw` | Ladder/Onsets.lean | 221 | exact (note 7: "finite digraph problem" is `Digraph.problem V E T` with `[Fintype V]`) |
| 1.5(i), `𝒯(E1)` | `MPC.E1.trueRungs` | Ladder/Onsets.lean | 405 | exact (note 29) |
| 1.5(i), onsets | `MPC.E1.onsets` | Ladder/Onsets.lean | 410 | exact |
| 1.5(ii) | `MPC.E1.no_terminalLaw` | Ladder/Onsets.lean | 428 | exact ((4) and (5) at `z` written out, as in D0.4) |
| 1.5(iii) | `MPC.E1.feasibleSets` | Ladder/Onsets.lean | 441 | exact (the plan `(z)` is `![z]`, note 29) |
| 1.5(iv) | `MPC.onsetS_of_unique` | Ladder/Onsets.lean | 460 | exact (note 30) |
| Control C1.1 | `MPC.Controls.C1_1` | Controls.lean | 223 | exact (note 31) |
| Control C1.2 | `MPC.Controls.C1_2` | Controls.lean | 282 | exact (note 31) |
| Control C1.3 | `MPC.Controls.C1_3` | Controls.lean | 348 | exact (note 31) |
| Control C1.4 | `MPC.Controls.C1_4` | Controls.lean | 388 | exact (note 31) |
| Control C2.1 | `MPC.Controls.C2_1` | Controls.lean | 399 | exact (note 31) |

### M5

| Item | Declaration | File | Line | Prover's note |
|---|---|---|---|---|
| 1.2 | `MPC.realisation` | Ladder/Realisation.lean | 355 | exact (note 32) |
| 1.3 | `MPC.rung_implication_iff` | Ladder/Realisation.lean | 367 | exact (`List.TFAE` of (i)–(iii), note 33) |
| 1.4(iii) | `MPC.onset_pair_realised` | Ladder/Realisation.lean | 389 | exact (note 32); module Ladder/Realisation, as in spec revision 5 (note 34) |

### M6

| Item | Declaration | File | Line | Prover's note |
|---|---|---|---|---|
| 3.6(a), `R = (−∞,0]` and `S ∩ R = {0}` | `MPC.Example1.reach_eq` | Terminal/Example1.lean | 160 | exact (conjunction; notes 36, 37) |
| 3.6(a), `X_N = [−√q_N, √q_N]` | `MPC.Example1.feasible_eq` | Terminal/Example1.lean | 217 | exact (`N ≥ 1` is `1 ≤ N`) |
| 3.6(a), `(q_N)` strictly increasing | `MPC.Example1.q_strictMono` | Terminal/Example1.lean | 225 | stronger (also `q_0 < q_1`); step: specialise to indices `N ≥ 1`, i.e. `q_N < q_{N+1}` for `N ≥ 1` (notes 37, 46) |
| 3.6(a), `q_N → q_∞`, the unique positive solution of `q = 1/4 + q^{1/4}` | `MPC.Example1.q_tendsto` | Terminal/Example1.lean | 230 | exact (note 37) |
| 3.6(a), `⋃_{N≥1} X_N = (−√q_∞, √q_∞)` | `MPC.Example1.iUnion_feasible` | Terminal/Example1.lean | 236 | exact |
| 3.6(b), `CL(ℝ)` with `κ_f ≡ 0`, `W* = C* = ℝ` | `MPC.Example1.classical` | Terminal/Example1.lean | 256 | exact (note 38) |
| 3.6(b), `P[ℝ]`: `X_N = ℝ`, `V_N ≡ 0`, the zero plan is the unique optimal plan | `MPC.Example1.zero_unique_optimal` | Terminal/Example1.lean | 286 | exact (note 38) |
| 3.6(c) | `MPC.Example1.closedLoop` | Terminal/Example1.lean | 396 | exact (note 39) |
| Control C3.2 | `MPC.Controls.C3_2` | Controls.lean | 423 | exact |

### M7

| Item | Declaration | File | Line | Prover's note |
|---|---|---|---|---|
| 5.1, `RSF_N ⇒ RSF_{N+1}` | `MPC.FinRobust.rsf_succ` | Robust/Finite.lean | 189 | exact (`N ≥ 1` is `[NeZero N]`, note 40) |
| 5.1, `(∃ N ≥ 1, RSF_N) ⇔ (X_N)` eventually constant | `MPC.FinRobust.rsf_iff_eventuallyConst` | Robust/Finite.lean | 193 | exact (note 40) |
| 5.1, "in that case `N^r_S ≤ 2^n`" | `MPC.FinRobust.onset_le_two_pow` | Robust/Finite.lean | 211 | exact |
| 5.2, `X_N = enc(min(N, 2^k − 1))` | `MPC.Counter.orbit` | Robust/Counter.lean | 269 | exact (note 41) |
| 5.2, `N^r_S(C_k) = 2^k`; `n = 2k`, `N^r_S = 2^{n/2}` | `MPC.Counter.onset` | Robust/Counter.lean | 279 | exact (conjunction; note 41) |
| 5.3 | `MPC.FinRobust.cpre_iff_monotone` | Robust/Finite.lean | 222 | exact |
| 5.4a | `MPC.FinRobust.decision_criterion` | Robust/Finite.lean | 246 | exact (the chain of two `⇔` as a conjunction) |
| D5.3, presentations | `MPC.DualRail.exists_presentation` | Robust/DualRail.lean | 119 | exact (note 42) |
| 5.4b, `CPre(enc b) = enc(G b)` | `MPC.DualRail.cpre_enc` | Robust/DualRail.lean | 152 | exact (note 42) |
| 5.4b, `X_N = enc(G^N(b₀))` | `MPC.DualRail.orbit` | Robust/DualRail.lean | 166 | exact |
| 5.4b, `(∃ N ≥ 1, RSF_N) ⇔` orbit eventually constant | `MPC.DualRail.rsf_iff` | Robust/DualRail.lean | 173 | exact |
| 5.4c, `Y_{N+1} = Pre_R(Y_N)` | `MPC.Nominal.Y_succ` | Robust/Nominal.lean | 31 | exact |
| 5.4c, `Pre_R` preserves arbitrary unions | `MPC.Nominal.preR_sUnion` | Robust/Nominal.lean | 45 | stronger (no nominal hypothesis); step: the item adds the hypothesis `IsNominal`, which is dropped (notes 43, 46) |
| 5.4c, `RSF_N ⇔ Y_{N−1} ⊆ Y_N` | `MPC.Nominal.rsf_iff` | Robust/Nominal.lean | 61 | exact |
| 5.5(a) | `MPC.Nominal.onset_le_two_pow` | Robust/Nominal.lean | 78 | exact (`m = \|R\|` is `P.R.card`) |
| 5.5(b) | `MPC.Wielandt.onset` | Robust/Nominal.lean | 237 | exact (note 44) |
| Control C5.1 | `MPC.Controls.C5_1` | Controls.lean | 445 | exact |
| Control C5.2 | `MPC.Controls.C5_2` | Controls.lean | 454 | exact |
| Control C5.3 | `MPC.Controls.C5_3` | Controls.lean | 488 | exact (with `IsNominal`, note 45) |
| 5.4, complexity classification (PSPACE-completeness; polynomial time for nominal systems), and 5.5(c) | — | — | — | not Lean targets (spec §8: "Only 5.4a–5.4c are Lean targets"; 5.5(c) is "cited, outside the Lean development") |

### M8

| Item | Declaration | File | Line | Prover's note |
|---|---|---|---|---|
| 6.0(a) | `MPC.CT.value_add` | Sampled/System.lean | 130 | exact (note 47) |
| 6.0(b) | `MPC.CT.reach_add_subset` | Sampled/System.lean | 151 | exact |
| 6.0(c), `Λ_δ(α,β) ⇒ Λ_δ(α+γ, β−γ)` for `0 ≤ γ ≤ β` | `MPC.CT.diag_shift` | Sampled/System.lean | 162 | exact (`γ : ℝ≥0`, so `0 ≤ γ` is automatic) |
| 6.0(c), `Λ_δ(α,β) ⇒ Λ_δ(α,β′)` for `β′ ≥ β` | `MPC.CT.diag_mono` | Sampled/System.lean | 171 | exact |
| 6.1 | `MPC.CT.sh_iff` | Sampled/Shift.lean | 26 | exact (conjunction of the two forms; note 48) |
| 6.2 | `MPC.CT.sh_mono` | Sampled/Shift.lean | 57 | exact (`0 < δ ≤ T ≤ T′`) |
| 6.3 | `MPC.CT.sh_mul` | Sampled/Shift.lean | 66 | exact (`(k−1)δ` is `((k : ℝ≥0) − 1) * δ`, note 48) |
| 6.5 | `MPC.CT.sh_of_terminal` | Sampled/Shift.lean | 99 | exact (`0 < δ ≤ T`) |
| 6.4(a) | `MPC.Rot.sh_nat` | Sampled/Rotation.lean | 393 | exact (either cost; note 49) |
| 6.4(b), with "in particular" | `MPC.Rot.not_sh` | Sampled/Rotation.lean | 411 | exact (conjunction; either cost; note 49) |
| 6.4(c) | `MPC.Rot.sh_iff` | Sampled/Rotation.lean | 497 | exact (cost (i); note 49) |
| Control C6.1 | `MPC.Controls.C6_1` | Controls.lean | 503 | exact (for each cost `c : Rot.Cost`; note 50) |

## Definitions

| Item | Spec notation | Declaration | File | Line |
|---|---|---|---|---|
| D0.1 | `P = (X, U, f, Z, ℓ, V_f, X_f)` | `MPC.Problem` | Basic/Problem.lean | 30 |
| D0.2 | `φ_N`, `Adm_N`, `J_N` | `MPC.Problem.finalState`, `.Adm`, `.cost` | Basic/Problem.lean | 49, 55, 60 |
| D0.2 | `A_N(x)`, `V_N(x)`, `X_N` | `MPC.Problem.admSet`, `.value`, `.feasible` | Basic/Problem.lean | 65, 69, 73 |
| D0.2 | prefix states `s_i` | `MPC.Problem.prefixState` | Basic/Problem.lean | 92 |
| D0.3 | `R_b`, `R = R_1` | `MPC.Problem.reach`, `.R` | Basic/Problem.lean | 79, 84 |
| Lemma 0(a) | `Pre_k`, `C_k` | `MPC.Problem.Pre`, `.prefixCost` | Basic/Lemma0.lean | 42, 46 |
| D0.4 | (4)–(6) at `x`; on `S` | `MPC.Problem.TerminalLawAt`, `.TerminalLaw` | Basic/Properties.lean | 39, 44 |
| D0.5 | `S_N` | `MPC.Problem.ShiftProp` | Basic/Properties.lean | 52 |
| D0.6 | `WTC_N` | `MPC.Problem.WTC` | Basic/Properties.lean | 62 |
| D0.7 | feasibility-only (predicate; version of `P`); strong feasibility | `MPC.Problem.IsFeasibilityOnly`, `.feasibilityOnly`, `.StrongFeasible` | Basic/Properties.lean | 69, 74, 82 |
| D0.7 | digraph problem `P(V,E,T)` | `MPC.Digraph.problem` | Basic/Properties.lean | 199 |
| D0.8 | `u⁺`; closed-loop sequence | `MPC.Problem.shiftedPlan`, `.IsClosedLoop` | Basic/Properties.lean | 130, 136 |
| D1.1 | `Λ(a,b)` | `MPC.Problem.Rung` | Ladder/Rungs.lean | 180 |
| D1.1 | `Ω` | `MPC.Omega` | Ladder/Rungs.lean | 97 |
| D1.1 | `𝒯(P)` | `MPC.Problem.trueRungs` | Ladder/Rungs.lean | 184 |
| D1.1 | up-set; `↑p` | `MPC.IsUpSet`, `MPC.principalUpSet` | Ladder/Rungs.lean | 101, 105 |
| D1.2 | `β_a(P)` | `MPC.Problem.profile` | Ladder/Rungs.lean | 188 |
| D1.2 | admissible `β`; `U_β`; `β^U` | `MPC.IsAdmissibleProfile`, `MPC.ofProfile`, `MPC.profileOf` | Ladder/Rungs.lean | 115, 119, 123 |
| D1.2 | `ρ_a = β_a − 1` | `MPC.rhoOf` | Ladder/Rungs.lean | 128 |
| D1.3 | `N_S`, `N_T` | `MPC.Problem.onsetS`, `.onsetT` | Ladder/Rungs.lean | 193, 197 |
| Lemma 1.1(5), D3 | "the infimum is attained" | `MPC.InfAttained` | Ladder/Rungs.lean | 73 |
| D2 | `Rep_b(N)` | `MPC.Problem.Rep` | Committed.lean | 84 |
| D2 | `W_b(x,p)`, `B_b(x,p)` | `MPC.Problem.warmClass`, `.warmValue` | Committed.lean | 91, 96 |
| D2 | b-warm ε-sequence | `MPC.Problem.IsWarmSeq` | Committed.lean | 102 |
| D3 | `P[S]` | `MPC.Problem.withTerminal` | Terminal/Reached.lean | 32 |
| D3 | `Γ_S(y)` | `MPC.Problem.Gamma` | Terminal/Reached.lean | 40 |
| D3 | `WTC(S)`, `CL(S)` | `MPC.Problem.WTCSet`, `.CL` | Terminal/Reached.lean | 44, 48 |
| D3 | `𝒲`, `𝒞`, `W*`, `C*` | `MPC.Problem.wtcFamily`, `.clFamily`, `.wStar`, `.cStar` | Terminal/Reached.lean | 52, 56, 60, 64 |
| 3.5 | the one-point system | `MPC.GapExample.problem` | Terminal/Reached.lean | 310 |
| D4 | robust problem `(f, Z, W(·,·), ℓ, V_f, X_f)` | `MPC.RobustProblem` | Robust/Policies.lean | 32 |
| D4 | `Policy N x` (leaf, node) | `MPC.RobustProblem.Policy` | Robust/Policies.lean | 55 |
| D4 | worst-case cost `J` | `MPC.RobustProblem.Policy.J` (equations `J_leaf`, `J_node`) | Robust/Policies.lean | 66 (76, 80) |
| D4 | first input of `π = node u σ` | `MPC.RobustProblem.Policy.firstInput` (`firstInput_node`) | Robust/Policies.lean | 71 (86) |
| D4 | `V^r_N`, `X^r_N` | `MPC.RobustProblem.value`, `.feasible` | Robust/Policies.lean | 144, 148 |
| D4 | `Succ(x,u)`, `R^r` | `MPC.RobustProblem.Succ`, `.Rr` | Robust/Policies.lean | 152, 156 |
| D4 | `RS_N`, `Σ_N`, `P_N`, `RSF_N` | `MPC.RobustProblem.RS`, `.SigmaCond`, `.Pointwise`, `.RSF` | Robust/Policies.lean | 162, 169, 175, 179 |
| D4 | disturbance rule | `MPC.RobustProblem.IsDisturbanceRule` | Robust/Policies.lean | 184 |
| 4.2 | `P_g = (X, U, g, Z, ℓ, V_f, X_f)` | `MPC.RobustProblem.detProblem` | Robust/MinMax.lean | 39 |
| C4.1 | the system `E_R` | `MPC.Controls.ER` (states `MPC.Controls.ERState`) | Controls.lean | 75 (68) |
| C4.2 | the system of C4.2 | `MPC.Controls.ER2` (states `MPC.Controls.ER2State`) | Controls.lean | 186 (181) |
| 1.5 | `E1 = P({c,z}, E, {z})`; states; edges `E` | `MPC.E1.problem`; `MPC.E1.State`; `MPC.E1.edges`, `MPC.E1.E` | Ladder/Onsets.lean | 372; 352; 362, 366 |
| 3.6 | the system of Example 1 | `MPC.Example1.problem` | Terminal/Example1.lean | 33 |
| 3.6 | `q_N`; `q_∞` | `MPC.Example1.q`, `MPC.Example1.qInf` | Terminal/Example1.lean | 59, 96 |
| 3.6(c) | `p_N` | `MPC.Example1.pPlan` | Terminal/Example1.lean | 317 |
| D5.1 | finite robust feasibility system | `MPC.FinRobust` | Robust/Finite.lean | 25 |
| D5.1 | `CPre`, `X_N`, `RSF_N`, `N^r_S` | `MPC.FinRobust.cpre`, `.feas`, `.RSF`, `.onset` | Robust/Finite.lean | 79, 83, 87, 91 |
| D5.1 | nominal; `R`; `Y_N`; `Pre_R` (5.4c) | `MPC.FinRobust.IsNominal`, `.R`, `.Y`, `.preR` | Robust/Finite.lean | 95, 99, 103, 107 |
| D5.2 | `enc`; successor sets; `C_k` | `MPC.Counter.enc`, `MPC.Counter.succSets`, `MPC.Counter.system` | Robust/Counter.lean | 61, 71, 80 |
| D5.3 | terms; satisfaction; presentation | `MPC.DualRail.Term`, `MPC.DualRail.Sat`, `MPC.DualRail.Presentation` | Robust/DualRail.lean | 27, 31, 37 |
| D5.3 | minterm; `rails`; `enc`; `succ` of `DR`; `DR` | `MPC.DualRail.minterm`, `.rails`, `.enc`, `.succSets`, `.system` | Robust/DualRail.lean | 52, 56, 60, 65, 77 |
| 5.5(b) | Wielandt system `W_n` | `MPC.Wielandt.system` | Robust/Nominal.lean | 104 |
| C5.3 | nominal 2-cycle | `MPC.Controls.C53.system` | Controls.lean | 467 |
| D6.1 | abstract time-invariant control system | `MPC.CTSystem` | Sampled/System.lean | 27 |
| D6.2 | `A_T(x)`, `J_T(x,u)`, `V_T(x)`, `R_t` | `MPC.CTSystem.admSet`, `.J`, `.value`, `.reach` | Sampled/System.lean | 61, 65, 69, 73 |
| D6.3 | `SH(T,δ)`; `Λ_δ(α,β)` | `MPC.CTSystem.SH`, `.Diag` | Sampled/System.lean | 79, 85 |
| D6.4 | signals; concatenation | `MPC.Rot.Signal`, `MPC.Rot.app` | Sampled/Rotation.lean | 34, 53 |
| D6.4 | `exp(2πiθ)`; flow; sector `X_f` | `MPC.Rot.e`, `MPC.Rot.flow`, `MPC.Rot.sector` | Sampled/Rotation.lean | 192, 270, 239 |
| D6.4 | costs (i), (ii); `ROT(ε, a, cost)` | `MPC.Rot.Cost`, `MPC.Rot.cost`, `MPC.Rot.system` | Sampled/Rotation.lean | 258, 265, 274 |
| D6.4 | `T_c`; `D_ε` | `MPC.Rot.Tc`, `MPC.Rot.D` | Sampled/Rotation.lean | 329, 333 |
| C1.2 | `P({0,1,2,3}, E, {0,1})` | `MPC.Controls.C12.problem` (edges `C12.edges`, `C12.E`) | Controls.lean | 267 (257, 261) |
| C1.3 | `P({0,1}, E, {0})` | `MPC.Controls.C13.problem` (edges `C13.edges`, `C13.E`) | Controls.lean | 317 (307, 311) |
| C1.4 | `P({0,1,2,3}, E, {3})` | `MPC.Controls.C14.problem` (edges `C14.edges`, `C14.E`) | Controls.lean | 374 (364, 368) |
| 1.2 | path gadget (vertices `v_d`, `w`, `r`) | `MPC.Digraph.Gadget.Vtx`, `.E`, `.T` | Ladder/Realisation.lean | 124, 129, 139 |
| 1.2 | disjoint union of digraphs on `ι × W` | `MPC.Digraph.unionE`, `.unionT` | Ladder/Realisation.lean | 68, 72 |
| 1.2 | the 2-cycle (realises `U = ∅`) | `MPC.Digraph.Cycle.E`, `.T` | Ladder/Realisation.lean | 240, 244 |

## Representation choices and equivalence lemmas

1. **`N ≥ 1` in D0.5, D0.7, D1.3 (`N_S`), D2 and 2.6** is the instance argument `[NeZero N]`,
   which provides the index `0 : Fin N`, so `u 0` is literally `u₀`. Equivalence lemma:
   `MPC.neZero_iff_one_le : NeZero N ↔ 1 ≤ N` (Basic/Properties.lean:28). Likewise `b ≥ 1` in
   2.1–2.4 is `[NeZero b]`. Where `N ≥ 1` is only a hypothesis (3.1, 3.3–3.5, `N_T`) it is
   written `1 ≤ N`.
2. **`N ≥ 1` in D0.8** is written as the horizon `M + 1` (convention C1), because
   `Fin.tail`/`Fin.snoc` need a successor length.
3. **"∀ i < N, … u_i …"** is `∀ i : Fin N, …`, and **"Σ_{i<N}"** is `∑ i : Fin N` (Mathlib
   `Fin.forall_iff`, `Fin.sum_univ_eq_sum_range`). "Σ_{k<K}" over time is
   `∑ k ∈ Finset.range K`.
4. **Prefix states** are a function `prefixState x u : ℕ → X`. On `i ≤ N` it satisfies the
   defining equations of D0.2 (`prefixState_zero`, `prefixState_succ_of_lt`; Problem.lean:101,
   105). Beyond `N` it stays at `s_N`; those values never occur in any statement.
   `finalState_eq_prefixState : φ_N(x,u) = s_N` (Problem.lean:134).
5. **Lemma 0(a), cost.** `cost_append` keeps the hypothesis "in that case". The unconditional
   identity is `cost_append_eq` (Lemma0.lean:130).
6. **`X_N`** is `{x | A_N(x) ≠ ∅}` verbatim; `mem_feasible_iff` (Problem.lean:143) gives the
   `Set.Nonempty` form.
7. **Digraph problems.** `MPC.Digraph.problem V E T` takes `[Fintype V]` ("for a finite type `V`").
   "Its plans are walks": `MPC.Digraph.adm_iff_walk` (Properties.lean:223).
8. **Feasibility-only problems** are a predicate (`IsFeasibilityOnly`) and a construction
   (`feasibilityOnly`), linked by `feasibilityOnly_eq_self` (Properties.lean:88).
9. **Up-sets** (D1.1) include the condition `S ⊆ Ω`, since the spec defines up-sets as subsets of
   `Ω`. `Ω` carries the product order of `ℕ × ℕ`, which is componentwise.
10. **"The infimum is attained"** (Lemma 1.1(5), D3) is
    `InfAttained A :⇔ ∃ c ∈ A, (c : EReal) = ⨅ c' ∈ A, (c' : EReal)`: the infimum, taken in
    `EReal`, belongs to `A`. Equivalence with "`A` has a least element": `MPC.infAttained_iff`
    (Rungs.lean:77). In Lemma 1.1(5) the set is written inline as in the spec; it is
    `Γ_{X_f}(y)` of D3.
11. **The notation `ρ`** (D1.2) is `MPC.rhoOf β a := ENat.map (fun n => (n : ℤ) − 1) (β a)` in
    `WithTop ℤ`. Equivalence lemmas: `rhoOf_eq_neg_one_iff` (`ρ_a = −1 ⇔ β_a = 0`, the claim of
    D1.2), `rhoOf_add_one` (`ρ + 1 = β`) and `rhoOf_injective` (Rungs.lean:132, 145, 156).
12. **D2 horizons.** Theorems 2.1–2.4 use the horizon `b + a`, as the spec allows, so that a plan
    splits as `Fin.append p q` with `p` the first `b` inputs. 2.5 and 2.6 use a general horizon
    `N`. The definitions take `(N b : ℕ) [NeZero N]`.
13. **D2 index condition.** "∀ i, i + 1 < b ⇒ v_i = u_{i+1}" is written
    `∀ i (hib : i + 1 < b) (hiN : i + 1 < N), v_i = u_{i+1}`. The guard `i + 1 < N` only makes
    `u_{i+1}` well typed and follows from `i + 1 < b` when `b ≤ N`, as always in D2. Equivalence
    lemmas, whose right-hand sides are the text of D2 without the guard:
    `MPC.Problem.rep_iff_of_le` for `Rep` (Committed.lean:116) and
    `MPC.Problem.mem_warmClass_iff_of_le` for `W_b`, hence `B_b` and `IsWarmSeq`
    (Committed.lean:109).
14. **b-warm ε-sequences.** The standing requirement "every `ε_k > 0`" is the first conjunct of
    `IsWarmSeq`.
15. **`Rep` vs. `W`/`B`.** `rep_iff_warmValue_le` (Committed.lean:126): `Rep_b(N)` holds iff
    `B_b(x,u) ≤ J_N(x,u) − ℓ(x,u_0)` for every admissible `u`.
16. **Theorem 2.5.** `N ≥ 1`, needed to form `p_0` in `W_b` and `B_b`, is not an extra hypothesis:
    the statement builds the instance from `1 ≤ b′ ≤ b ≤ N` (`haveI : NeZero N := ⟨by omega⟩`).
17. **D3.** The terminal set of the underlying problem plays no role; every D3 notion refers to
    `P.withTerminal S`. `WTC(S)` is named `WTCSet`, because `WTC` is `WTC_N` of D0.6. In 3.5 the
    one-point type `{0}` is `Fin 1`, and the base terminal set is `Set.univ`.
18. **Multi-part items** are either conjunctions in one declaration (1.1(ii), 1.1(iii), 1.5(ii),
    1.5(iii), 3.1, 3.3, 3.4, 3.5, 4.3, 4.4(ii)) or split into several declarations (Lemma 1.1(4),
    Lemma 1.1(5), 1.1(i), 1.4(i), 1.4(ii), 1.5(i), 2.2, 2.5, 2.6, 3.2, 4.2, 4.3, 4.4).
19. **`N ≥ 1` in D4** (`RS_N`, `Σ_N`, `P_N`, `RSF_N`, 4.1–4.5) is `[NeZero N]`, as in D0.5.
    `V^r_{N−1}` and `X^r_{N−1}` are written with the natural-number subtraction `N - 1`, which is
    the predecessor of `N` when `N ≥ 1`.
20. **"Every `π = node u σ ∈ Policy N x`"** (D4, `RS_N`; 4.4(iii)) is "every `π : Policy N x`"
    with `u = π.firstInput`, since for `N ≥ 1` every policy is a node. Equivalence lemmas:
    `RobustProblem.rs_succ_iff` (MinMax.lean:47) states `RS_{M+1}` literally with `node u hu σ`,
    and `Policy.exists_eq_node` (Policies.lean:98) shows that every `π : Policy (M+1) x` equals
    `node π.firstInput hu σ`.
21. **Sequences in 4.4.** "Sequences `x_k` and `π_k ∈ Policy N x_k`" are `x : ℕ → X` and the
    dependent function `π : ∀ k, Policy N (x k)`. In 4.4(i), "they start at `x_0` and `π_0`" is
    the equality `⟨x 0, π 0⟩ = ⟨x₀, π₀⟩` in `Σ y, Policy N y`, which is equivalent to
    `x 0 = x₀ ∧ π 0 ≍ π₀` (Mathlib `Sigma.mk.inj_iff`).
22. **4.4(ii).** "For all `k` and `K`: …" is the conjunction `(∀ k, (x_k,u_k) ∈ Z ∧ x_k ∈ X^r_N) ∧
    ∀ K, Σ_{k<K} … ≤ …`. The sum bound is an inequality in `EReal`, since `J` takes values in
    `EReal` (D4); the real sums are coerced. "For some `w_k ∈ W(x_k,u_k)`" is
    `∃ w ∈ W(x_k,u_k), …` inside `∀ k`.
23. **Names.** `Σ_N` is `SigmaCond` (`Σ` is a reserved token in Lean); `P_N` is `Pointwise`;
    `P_g` is `detProblem g`. The worst-case cost keeps the spec's name `J`.
24. **Theorem 4.2, deterministic case.** "There is `g` with `Succ(x,u) = {g(x,u)}` for all
    `(x,u) ∈ Z`" is the pair of arguments `(g, hg)`, because the conclusion `RS_N ⇔ S_N(P_g)`
    mentions `g`.
25. **Theorem 4.3.** The chain "`Σ_N ⇒ (∀x, V^r_{N+1}(x) ≤ V^r_N(x)) ⇒ Σ_{N+1}`" is stated as the
    conjunction of its two implications.
26. **Disturbance rules** require `ω_k(x,u) ∈ W(x,u)` only for `(x,u) ∈ Z`, as in D4.
27. **Controls C4.1 and C4.2** use `U = Unit` (one input per state) and `W = Bool` with
    `W(x,u) = Bool`. At a state with a single successor, both disturbances lead to it. In C4.1,
    `V_f(x)` is unspecified by the spec and irrelevant (`x ∉ X_f`); it is set to `0`. In C4.2 the
    input of `y₁` and `y₂` is excluded by `Z = {(x, ())}`.
28. **`N ≥ 1` in Theorem 1.4(ii).** In "`S_N ⇔ N_S ≤ N`" it is `[NeZero N]`, because `S_N` (D0.5)
    needs the instance. In "`WTC_N ⇔ N_T ≤ N`" it is the hypothesis `1 ≤ N` (note 1). It cannot be
    dropped: `WTC_0` may hold while `N_T ≥ 1`. `N_S`, `N_T` are compared with `(N : ℕ∞)`.
29. **E1 (Theorem 1.5).** The state set `{c,z}` is the two-constructor type `E1.State`, and
    `E1 = Digraph.problem E1.State E {z}` with `E x y :⇔ (x,y) ∈ {(c,c),(c,z),(z,c)}` (a `Finset`
    of pairs, so that `E` is decidable). In 1.5(i), `{ (a,N) ∈ Ω : a ≥ 1 }` is
    `{p | p ∈ Omega ∧ 1 ≤ p.1}`. In 1.5(iii) the one-step plan `(z)` is `![z] : Fin 1 → E1.State`,
    and `{c,z}` is the `Set` literal `{c, z}`.
30. **"The state type has exactly one element"** (1.5(iv)) is `∃ x₀ : X, ∀ x, x = x₀`; it is
    equivalent to `Nonempty (Unique X)` by `MPC.exists_forall_eq_iff_nonempty_unique`
    (Onsets.lean:454). `N_S ∈ {1, ∞}` is
    `N_S = 1 ∨ N_S = ⊤`.
31. **Controls C1.1–C1.4, C2.1.** The vertex sets `{0,1,2,3}` and `{0,1}` are `Fin 4` and `Fin 2`;
    edge relations are given by `Finset`s of pairs. Feasible and reach sets are computed as
    `Finset`s (`Digraph.stepF`, `stepR`, `iterF`, `iterR`; `feasible_eq_iterF`, `reach_eq_iterR`
    turn them into the sets `X_N`, `R_b`) and compared by `decide` (allowed by spec §10, revision
    4). For C1.2 and C1.4, `Digraph.rung_iff_le_add` reduces `Λ(a,b) ⇔ k ≤ a + b` for all `a, b` to
    `a, b ≤ K` once the `Finset`s are stationary; for C1.3 the feasible sets alternate and
    `C13.not_rung` uses their period 2. A profile "`β = (k, k−1, …, 1, 0, 0, …)`" is stated as
    `∀ a, β_a = ((k − a : ℕ) : ℕ∞)` (truncated subtraction); `β = (∞, 0, 0, …)` in C1.1 is
    `β_0 = ⊤ ∧ ∀ a ≥ 1, β_a = 0`. In C1.2, `R` is `Problem.R = R_1` (D0.3). In C2.1, `(c,z)` is
    `![c, z] : Fin 2 → E1.State`, and `Rep_b(2)`, `W_2(c,·)` are `E1.problem.Rep 2 b`,
    `E1.problem.warmClass 2 2 c ·`.
32. **"There is a finite digraph problem P with …"** (1.2, 1.4(iii)) is
    `∃ (V : Type) (_ : Fintype V) (E : V → V → Prop) (T : Set V), … (Digraph.problem V E T) …`:
    a finite type of vertices (note 7), a relation and a terminal set. The vertex type lives in
    `Type`, the universe of 1.3(ii). In 1.4(iii), `p, q ∈ ℕ∞` and the hypotheses are
    `1 ≤ p`, `p ≤ q` and `p = 1 → q = 1`.
33. **Theorem 1.3.** "For `p, q ∈ Ω` the following are equivalent" is the hypotheses
    `p ∈ Omega`, `q ∈ Omega` and the conclusion `List.TFAE [(i), (ii), (iii)]` (Mathlib: any two
    members of the list are equivalent). (ii) quantifies over `X U : Type` and `P : Problem X U`;
    (iii) over `V : Type`, `[Fintype V]`, `E` and `T`, as in note 32.
34. **Module of 1.4(iii).** `onset_pair_realised` lives in Ladder/Realisation.lean, because its
    proof uses Theorem 1.2 and Ladder/Realisation imports Ladder/Onsets. The Leader accepted this
    placement after `docs/REVIEW_M5.md` (M5-3), and spec revision 5 places 1.4(iii) in
    Ladder/Realisation (§2, §11, §13). Proof: `realisation` applied to the
    up-set `{(a,N) ∈ Ω : (p ≤ a+1 ∧ p ≤ N) ∨ q ≤ N}`, together with Lemma 1.1(4).
35. **Construction behind 1.2** (`exists_digraph_rung_iff`, Realisation.lean:292). For
    `β = β^U` (Theorem 1.1): if `β ≡ ∞`, the 2-cycle has no true rung. Otherwise `K` is the least
    `a` with `β_a = 0` (then `β_a = 0` for all `a ≥ K`), and the digraph is the disjoint union over
    `i < K` of the path gadget with `x = i`, `M = i + (β_i − 1)` if `β_i < ∞` and `M = i` if
    `β_i = ∞` (the code's `i + ((β i).toNat − 1)`, as `ENat.toNat ⊤ = 0`), and `inf :⇔ β_i = ∞`, whose rungs
    are `Λ(a,b) ⇔ ¬(a ≤ x ∧ (inf ∨ a + b ≤ M))` (`Gadget.rung_iff`). This gives
    `Λ(a,b) ⇔ β_a ≤ b`, hence `𝒯 = U_β = U` (`trueRungs_eq_ofProfile_of`).
36. **Example 1 (3.6).** `Example1.problem` has `X = U = ℝ`, `Z = {(x,u) : 0 ≤ u ≤ 1/4}`,
    `f(x,u) = −(x² − u)²`, `ℓ(x,u) = u²`, `V_f ≡ 0`, and terminal set `Set.univ`, which plays no
    role: `P[S]` is `Example1.problem.withTerminal S` (D3), so `P[ℝ]` is `withTerminal univ` and
    `P[[0,1]]` is `withTerminal (Icc 0 1)`. `R` is `Problem.R` of the system (by
    `reach_withTerminal` it is the same for every `P[S]`). The spec's remark "the LeanMPC paper
    writes the same system with `U = [0,1/4]` and `Z = X × U`" is marked "not a Lean target"
    (revision 5); it is not formalised.
37. **`q_N` and `q_∞`.** The sequence `(q_N)_{N≥1}` is `Example1.q : ℕ → ℝ` with `q 0 = 0` and
    `q (N+1) = 1/4 + √√(q N)`; then `q 1 = 1/4` (`q_one`, Example1.lean:67) and
    `q_{N+1} = 1/4 + q_N^{1/4}` (`q_succ`, :65) for `N ≥ 1`, with `q^{1/4} = √√q` as in the spec.
    The extra value `q 0 = 0` only makes the statements stronger: `StrictMono q` includes
    `q_N < q_{N+1}` for `N ≥ 1`, and `Tendsto q atTop` is equivalent to the convergence of
    `(q_N)_{N≥1}`. `q_∞` is `qInf := ⨆ N, q N`; `q_tendsto` states that it is positive, solves
    `q = 1/4 + q^{1/4}`, is the only positive solution, and is the limit.
38. **Theorem 3.6(b).** "`CL(ℝ)` holds with `κ_f ≡ 0`" is `CL(univ)` together with
    `TerminalLaw (fun _ => 0) univ` for `P[ℝ]` (D0.4). "For every `x` the zero plan is the unique
    `u ∈ A_N(x)` with `J_N(x,u) = V_N(x)`" is: `0 ∈ A_N(x)`, `J_N(x,0) = V_N(x)`, and every
    `u ∈ A_N(x)` with `J_N(x,u) = V_N(x)` is `0` (`J_N` coerced to `EReal`).
39. **Theorem 3.6(c).** `N ≥ 4` is the horizon `N = M + 1` with `3 ≤ M` (D0.8 uses `M + 1`,
    convention C1). `p_N` is `pPlan N`, with `p_N(i) = 0` for `i + 3 < N`, `1/4` for
    `N − 3 ≤ i ≤ N − 2`, and `(17/256)⁴` for `i = N − 1`. "`x_k ≡ −1`, `u_k ≡ p_N`" is: any
    sequences `x`, `u` with `x k = −1` and `u k = p_N` for all `k`. `u_k⁺` is
    `shiftedPlan M (fun _ => 0) (x k) (u k)` (D0.8).
40. **D5.1 and Theorem 5.1.** `FinRobust X` takes `[Fintype X] [DecidableEq X]` (spec §8 code
    block). `X_N` is `feas N := cpre^[N] X_f`, so `feas 0 = X_f` and `feas (N+1) = cpre (feas N)`
    (`feas_zero`, `feas_succ`, Finite.lean:115, 117). `RSF_N` (`N ≥ 1`) takes `[NeZero N]` as in
    D4 (note 19); "some `RSF_N` with `N ≥ 1`" is `∃ N, ∃ _ : NeZero N, RSF N`
    (`neZero_iff_one_le`). `N^r_S` is `⨅ N, ⨅ _ : NeZero N, ⨅ _ : RSF N, (N : ℕ∞)` as in D1.3.
    `n = |X|` is `Fintype.card X`. "`(X_N)_N` is eventually constant" is
    `∃ K, ∀ N ≥ K, X_N = X_K`. The remark of D5.1 (link with Theorem 4) is not a Lean target
    (spec revision 5). The complexity classification of 5.4 and Theorem 5.5(c) are not Lean
    targets either (spec §8); see the last row of the M7 table.
41. **D5.2 and Theorem 5.2.** `C_k` is `Counter.system k`, with `k ≥ 1` as `[NeZero k]`; states
    `Fin k × Bool`, `p_i = (i, true)`, `q_i = (i, false)`. `enc(c)` is the image
    `univ.image (fun i => (i, testBit c i))` (literal); `mem_enc` (Counter.lean:99) gives
    `s ∈ enc c ⇔ s.2 = testBit c s.1`. `Counter.onset` also states `n = |Fin k × Bool| = 2k` and
    `N^r_S = 2^{n/2}`. The carry rule `Counter.testBit_succ_eq` (Counter.lean:25) is the
    arithmetic behind `CPre(enc c) = enc(c+1)` (`Counter.cpre_enc`, :191).
42. **D5.3.** `m ≥ 1` is `[NeZero m]` on the endpoints. A term is a pair `(A, B)` of finsets
    (`DualRail.Term`); the condition `A ∪ B ≠ ∅` is a field of `DualRail.Presentation` for every
    term of `Pos_j` and `Neg_j`, together with the two equivalences of the spec. "Every `G` has a
    DNF presentation: the minterms of `G` form one" is `exists_presentation`: there is a
    presentation whose `Pos_j`, `Neg_j` are the minterms of the `b` with `G(b)_j = true`,
    resp. `false`. `DR` is `DualRail.system G P b₀` for a presentation `P` and `X_f = enc(b₀)`.
    The orbit `(G^N(b₀))_N` is `G^[N] b₀`.
43. **Theorem 5.4c, unions.** "`Pre_R` preserves arbitrary unions" is: for any family
    `𝒴 : Set (Finset X)` and `Y` with `↑Y = ⋃_{Z ∈ 𝒴} ↑Z`, `↑(Pre_R Y) = ⋃_{Z ∈ 𝒴} ↑(Pre_R Z)`
    (unions taken in `Set X`, since `Y` must be a `Finset`). It holds for every system, so the
    nominal hypothesis of 5.4c is not needed for this part.
44. **Theorem 5.5(b).** `W_n` is `Wielandt.system n hn` with `hn : 2 ≤ n`; the states `0`, `1`,
    `i+1` are `⟨0, _⟩`, `⟨1, _⟩`, `⟨i+1, _⟩ : Fin n`, and "`i ≤ n − 2`" is `i + 1 < n`. The value
    `(n−1)² + 1` is the natural number `(n − 1)^2 + 1` cast to `ℕ∞`. Proof: `Wielandt.mem_feas`
    (Nominal.lean:162) characterises `X_N` through the numerical semigroup `⟨n, n−1⟩`
    (`mem_semigroup_of_ge`, `not_mem_semigroup`, :116, :127).
45. **Controls C5.1–C5.3.** C5.1 and C5.2 evaluate `Counter.onset` and `Wielandt.onset`. C5.3 is
    the nominal system on `Fin 2` with `succ(0) = {{1}}`, `succ(1) = {{0}}`, `X_f = {0}`
    (`Controls.C53.system`); `C5_3` states that it is nominal and that `RSF_N` fails for every
    `N ≥ 1` (by `decide` on the two residues of `N − 1` modulo 2).
46. **Stronger endpoints (spec §12.4, revision 6; accepted after `docs/REVIEW_M7.md`, M7-3, and
    `docs/REVIEW_M9.md`, M9-1).** Five declarations in four groups state strictly more than their
    item; the item follows in one step:
    - 2.3 remark (`value_bot_lt_of_nonneg`, `value_bot_lt_of_finite`): `V_N(s) > −∞` for every
      `N` and `s`; specialise `N := a + 1` and `s ∈ R_b`.
    - 3.6(a) (`Example1.q_strictMono`): `StrictMono q` on all of `ℕ`; specialise to `N ≥ 1`
      (`q_strictMono (Nat.lt_succ_self N)`).
    - 5.4c (`Nominal.preR_sUnion`): holds for every system; drop the hypothesis `IsNominal`.
    - 3.2, "in particular when U is finite" (`gamma_attained_of_finite`): the infimum of
      `Γ_S(y)` is attained for every `y` with `Γ_S(y) ≠ ∅`; specialise `y` to the elements of
      `S ∩ R` (`fun y _ => gamma_attained_of_finite P S y`).
47. **D6.1–D6.3 and Lemma 6.0.** `CTSystem` is the structure of the spec's code block (namespace
    `MPC`). Durations and times are `ℝ≥0` (convention C7), so `T − δ`, `β − γ` are truncated
    subtractions, equal to the real differences under the stated hypotheses `δ ≤ T`, `γ ≤ β`.
    `J_T(x,u)` does not depend on `T` and is `CTSystem.J x u`. `SH(T,δ)` is defined for all
    `T, δ : ℝ≥0`; every statement about it assumes `0 < δ ≤ T`, as in the spec (revision 5). In
    6.0(a), "`⨅ { … : dur u = s, adm x u }`" is `⨅ u, ⨅ (_ : dur u = s ∧ adm x u), …` in
    `EReal`.
48. **Theorems 6.1–6.3, 6.5.** 6.1 states both `SH(T,δ) ⇔ ∀ y ∈ R_δ, V_T(y) ≤ V_{T−δ}(y)` and the
    "i.e." form `SH(T,δ) ⇔ Λ_δ(T−δ, δ)`. In 6.3, "every integer `k ≥ 1`" is `k : ℕ` with
    `1 ≤ k`, and `(k−1)δ`, `kδ` are `((k : ℝ≥0) − 1) * δ` and `k * δ`.
49. **D6.4 and Theorem 6.4.** `ROT(ε, a, cost)` is `Rot.system ε a hε cost`; the hypothesis
    `hε : 0 < ε` is needed to form the empty signal, and the theorems also assume `ε < 1`,
    `0 < a < 1`. A signal is `Rot.Signal ε`: a duration `dur : ℝ≥0` and a measurable `u : ℝ → ℝ`
    (Borel) with `|u τ| ≤ ε` and `u τ = 0` for `τ ∉ [0, dur)`. Concatenation `Rot.app` is the
    spec's formula. `∫u` is the Lebesgue integral over `ℝ`, equal to `∫_0^t u` since `u` vanishes
    outside `[0,t)`. `exp(2πiθ)` is `Rot.e θ := Complex.exp (2 * π * I * θ)` (a literal
    abbreviation), the flow is the explicit formula `φ(z,u) = e(t + ∫u) · z` (revision 6), and
    the ODE description is a remark, not a Lean target. The costs are `Rot.Cost.zero` (`c ≡ 0`) and
    `Rot.Cost.sq` (`c(z,u) = ∫ u²`). "With either cost" is a universally quantified
    `c : Rot.Cost`. `T_c` and `D_ε` are `Rot.Tc ε a` and `Rot.D ε`; `T ≥ T_c` compares `(T : ℝ)`.
    Membership in `D_ε` is characterised by `Rot.mem_D_iff` (Rotation.lean:382).
50. **Control C6.1** is stated for an arbitrary cost `c : Rot.Cost`, i.e. for both costs
    (revision 6).

## Auxiliary lemmas (not endpoints)

| Declaration | Content | File:line |
|---|---|---|
| `MPC.ereal_coe_add_iInf` | `(c : EReal) + ⨅ i, g i = ⨅ i, (c + g i)` for real `c` | Lemma0.lean:23 |
| `MPC.Problem.adm_iff_pre`, `cost_eq_prefixCost` | explicit form via `Pre`, `C`, `φ` | Lemma0.lean:50, 56 |
| `MPC.Problem.finalState_append`, `pre_append_iff`, `prefixCost_append` | splitting of `φ`, `Pre`, `C` | Lemma0.lean:88, 94, 112 |
| `MPC.Problem.prefixState_snoc`, `finalState_snoc`, `pre_snoc_iff`, `adm_snoc_iff`, `prefixCost_snoc`, `cost_snoc` | appending one input | Lemma0.lean:150, 161, 169, 177, 183, 192 |
| `MPC.Problem.coe_add_value` | `c + V_N(y) = ⨅_{v ∈ A_N(y)} (c + J_N(y,v))` | Lemma0.lean:202 |
| `MPC.ereal_le_of_forall_pos_le_add`, `ereal_coe_add_le_coe_add_iff`, `exists_lt_of_biInf_lt`, `biInf_le_coe_iff` | `EReal` helpers | Rungs.lean:32, 42, 51, 58 |
| `MPC.Problem.reach_antitone`, `finalState_mem_reach` | `R_{b′} ⊆ R_b` for `b ≤ b′`; final states are reached | Rungs.lean:205, 210 |
| `MPC.Problem.value_zero_of_mem`, `value_zero_of_notMem`, `cost_nonneg`, `pre_succ_iff`, `prefixCost_succ` | value and cost API | Rungs.lean:233–258 |
| `MPC.rung_mono_right`, `rung_shift_iter`, `rung_one_iff_shiftProp`, `rung_zero_iff_wtc'` | rungs | Rungs.lean:281, 285, 308, 345 |
| `MPC.attained_of_wtc_of_finite` | `U` finite and `WTC_N` ⇒ the infima of Lemma 1.1(5) are attained | Rungs.lean:427 |
| `MPC.warmPlan`, `MPC.Problem.warmClass_append`, `warmValue_append`, `warmValue_le_iff` | for `u = Fin.append p q`: `W_b(x,u) = warmPlan p '' A_{a+1}(φ_b(x,p))` and `B_b(x,u) = C + V_{a+1}(φ_b(x,p))` | Committed.lean:46, 164, 179, 190 |
| `MPC.exists_warm_step`, `MPC.Problem.warmSeqOf` | one step and the recursion behind 2.3 | Committed.lean:290, 202 |
| `MPC.Problem.mem_admSet_withTerminal`, `admSet_withTerminal_inter`, `value_withTerminal_anti`, `gamma_inter_reach` | `P[S]` API | Reached.lean:110, 137, 126, 152 |
| `MPC.RobustProblem.Policy.firstInput_mem`, `J_nonneg`, `J_eq_zero` | first inputs are admissible; `J ≥ 0` if `ℓ, V_f ≥ 0`; `J = 0` if `ℓ ≡ 0 ≡ V_f` | Policies.lean:91, 117, 128 |
| `MPC.RobustProblem.value_zero_of_mem`, `value_zero_of_notMem`, `value_eq_top_of_notMem` | `V^r_0`; `V^r_N = ⊤` off `X^r_N` | Policies.lean:196, 201, 207 |
| `MPC.RobustProblem.exists_family_lt` | choice of sub-policies below a bound, for all disturbances at once | Policies.lean:224 |
| `MPC.ereal_le_of_forall_real_gt`, `ereal_le_coe_add_of_forall_gt`, `ereal_coe_sub_add`, `ereal_sub_add_le_sub_add` | `EReal` helpers | Policies.lean:237, 243, 255, 260 |
| `MPC.RobustProblem.value_det`, `Rr_det`, `iSup_of_det` | under determinism: `V^r = V^{P_g}` and `R^r = R(P_g)` | MinMax.lean:82, 100, 69 |
| `MPC.Controls.value_succ_unit_bool`, `ER_value_zero`, `ER_value_one`, `ER_value_two`, `ER_sigma_one` | value tables of C4.1 | Controls.lean:55, 97, 104, 125, 146 |
| `MPC.Problem.profile_le_iff`, `profile_eq_top_iff`, `MPC.profileOf_le_iff`, `profileOf_eq_top_iff` | `β_a ≤ b ⇔ Λ(a,b)`; `β_a = ∞ ⇔ ∀b, ¬Λ(a,b)`; same for `β^S` | Profiles.lean:54, 58, 63, 67 |
| `MPC.IsAdmissibleProfile.le_sub`, `profile_eq_profileOf_trueRungs`, `profileOf_principalUpSet` | `β_a ≤ n ⇒ β_{a+k} ≤ n − k`; `β(P) = β^{𝒯(P)}`; `β^{↑(0,k)}_a = k − a` | Profiles.lean:72, 152, 156 |
| `MPC.onsetS_le`, `le_onsetS`, `onsetT_le`, `le_onsetT`, `onsetS_eq_of`, `onsetS_eq_top_of`, `onsetT_eq_of`, `onsetT_eq_top_of` | `N_S`, `N_T` as minima | Onsets.lean:88–178 |
| `MPC.shiftProp_mono`, `wtc_mono`, `shiftProp_of_wtc` | `S_M ⇒ S_N`, `WTC_M ⇒ WTC_N` (`M ≤ N`); `WTC_N ⇒ S_N` | Onsets.lean:104, 111, 116 |
| `MPC.onsets_of_trueRungs_eq_principal`, `MPC.trueRungs_eq_principal_of` | `𝒯 = ↑(0,k)`, `k ≥ 1` ⇒ `N_S = N_T = k`; `(∀ a b, Λ(a,b) ⇔ k ≤ a+b) ⇒ 𝒯 = ↑(0,k)` | Onsets.lean:182, 340 |
| `MPC.Problem.rung_iff_of_isFeasibilityOnly`, `MPC.Digraph.rung_iff` | feasibility-only problems: `Λ(a,b) ⇔ R_b ∩ X_a ⊆ X_{a+1}` | Onsets.lean:64, 214 |
| `MPC.Digraph.stepF`, `stepR`, `iterF`, `iterR`, `feasible_eq_iterF`, `reach_eq_iterR`, `rung_iff_finset`, `rung_iff_le_add` | `X_N`, `R_b` and rungs of finite digraphs as `Finset` computations | Onsets.lean:232–324 |
| `MPC.E1.rung_iff` | `Λ_{E1}(a,b) ⇔ a ≥ 1` | Onsets.lean:390 |
| `MPC.trueRungs_eq_ofProfile_of`, `MPC.exists_digraph_rung_iff` | `(∀ a b, Λ(a,b) ⇔ β_a ≤ b) ⇒ 𝒯 = U_β`; every admissible `β` is the profile of a finite digraph | Realisation.lean:54, 292 |
| `MPC.Digraph.mem_feasible_succ_of_loop`, `mem_reach_of_loop`, `mem_feasible_of_loop` | vertices with a self-loop | Realisation.lean:36, 41, 47 |
| `MPC.Digraph.union_mem_feasible`, `union_mem_reach`, `union_rung_iff` | `X_a`, `R_b` and rungs of a disjoint union, componentwise | Realisation.lean:75, 90, 106 |
| `MPC.Digraph.Gadget.v_mem_feasible`, `v_mem_reach`, `rung_iff` | `X_a`, `R_b` and rungs of the path gadget | Realisation.lean:153, 180, 208 |
| `MPC.Digraph.Cycle.mem_feasible`, `mem_reach`, `not_rung` | the 2-cycle: `X_a = {a mod 2}`, `R_b = V`, no rung | Realisation.lean:247, 265, 271 |
| `MPC.Example1.q_one`, `q_succ`, `q_lt_succ`, `q_le_two`, `q_lt_qInf`, `qInf_pos`, `qInf_fixed`, `fixed_unique` | the sequence `q_N` and its limit | Example1.lean:67, 65, 74, 83, 102, 105, 113, 140 |
| `MPC.Example1.mem_feasible_iff_sq` | for `P[[0,1]]`: `x ∈ X_{N+1} ⇔ x² ≤ q_{N+1}` | Example1.lean:198 |
| `MPC.Example1.cost_eq_sum` | `J_N(x,u) = Σ_i u_i²` for every `P[S]` | Example1.lean:265 |
| `MPC.Example1.adm_seq`, `shiftedPlan_pPlan` | admissibility of `p_N` and of its shift at `−1` | Example1.lean:372, 384 |
| `MPC.exists_iterate_eq_iterate_succ` | pigeonhole: an eventually constant orbit in a finite set `T` has `g^[i] a = g^[i+1] a` for some `i < \|T\|` | Finite.lean:37 |
| `MPC.FinRobust.feas_zero`, `feas_succ`, `cpre_mono`, `cpre_empty`, `mem_R`, `onset_le`, `le_onset` | D5.1 API | Finite.lean:115–136 |
| `MPC.FinRobust.rsf_of_subset`, `feas_subset_succ_of_rsf`, `feas_stable`, `eventuallyConst_of_rsf` | `X_{N−1} ⊆ X_N ⇒ RSF_N ⇒ X_N ⊆ X_{N+1}`; stabilisation | Finite.lean:140, 144, 161, 166 |
| `MPC.Counter.testBit_succ_eq`, `mem_enc`, `all_ones_iff`, `cpre_enc` | carry rule; `CPre(enc c)` | Counter.lean:25, 99, 166, 191 |
| `MPC.DualRail.mem_enc`, `rails_subset_enc`, `enc_injective`, `sat_minterm` | `rails(t) ⊆ enc b ⇔ b ⊨ t`; `enc` injective; minterms | DualRail.lean:89, 97, 101, 107 |
| `MPC.Wielandt.mem_semigroup_of_ge`, `not_mem_semigroup`, `mem_feas`, `not_rsf` | the semigroup `⟨n, n−1⟩` and `X_N` of `W_n` | Nominal.lean:116, 127, 162, 229 |
| `MPC.CTSystem.value_le_J`, `J_app`, `app_mem_admSet`, `exists_split`, `value_le_value_of`, `value_eq_top` | D6.2 API | System.lean:90–118 |
| `MPC.CT.reach_anti` | `R_t ⊆ R_s` for `s ≤ t` | System.lean:157 |
| `MPC.Rot.app_u`, `integral_app`, `integral_sq_app`, `Signal.abs_integral_le` | `u ⊕ v = u + v(· − dur u)`; integrals add; `\|∫u\| ≤ εt` | Rotation.lean:123, 174, 179, 169 |
| `MPC.Rot.e_add`, `e_int`, `e_eq_e`, `polar`, `mem_sector_of`, `mem_sector_unit` | `exp(2πiθ)` and the sector | Rotation.lean:195, 202, 217, 230, 242, 246 |
| `MPC.Rot.exists_signal`, `exists_zero_signal`, `reach_univ`, `mem_D_iff` | signals with prescribed `∫u`; `R_δ = ℂ`; `D_ε` | Rotation.lean:351, 367, 375, 382 |
| `MPC.Controls.profile_onsets_of_principal`, `C12.rung_iff`, `C13.not_rung`, `C14.rung_iff` | rungs, profiles and onsets of the control systems | Controls.lean:246, 274, 333, 380 |

## Coverage of the specification (M9)

Every sentence of spec revision 7 that states or describes mathematics is placed in one of three
groups. `scripts/check_items.py` holds the full list of the rows below (every row of the endpoint
tables and of the three coverage tables) and fails if any of them is missing.

1. **Theorem parts and controls.** Every part of Lemma 0, Lemma 1.1, Theorems 1–6 (each
   numbered item, each lettered or roman sub-part, and each separate claim of an item, such as
   the three claims of 4.2) and every control C1.1–C6.1 has a row in the endpoint tables above
   (item, declaration, file, line).
2. **Claims stated inside definitions.** Besides the definitions themselves (table
   "Definitions"), the spec states the following claims inside D0–D6 and Lemma 1.1:

   | Spec | Claim | Declaration | File | Line |
   |---|---|---|---|---|
   | D0.2 | explicit form of `A_N` and `J_N` ("to be proved") | `MPC.Problem.adm_iff_explicit`, `MPC.Problem.cost_eq_explicit` | Basic/Problem.lean | 175, 187 |
   | D0.7 | "Strong feasibility at N is S_N of the feasibility-only version" | `MPC.Problem.StrongFeasible` (definition), `MPC.Problem.strongFeasible_iff` | Basic/Properties.lean | 82, 113 |
   | D0.7 | "Its plans are walks" (digraph problems) | `MPC.Digraph.adm_iff_walk` | Basic/Properties.lean | 223 |
   | D0.8 | "i.e. (u_1,…,u_{N−1}, κ_f(φ_N(x,u)))" | `MPC.Problem.shiftedPlan_castSucc`, `MPC.Problem.shiftedPlan_last` | Basic/Properties.lean | 147, 152 |
   | D1.2 | "The subtraction is truncated in ℕ∞, so 0 − 1 = 0" | `MPC.IsAdmissibleProfile` uses the subtraction of `ℕ∞`, which is truncated; `0 − 1 = 0` is Mathlib's `zero_tsub` | Ladder/Rungs.lean | 115 |
   | D1.2 | "ρ_a = −1 exactly when β_a = 0" | `MPC.rhoOf_eq_neg_one_iff` | Ladder/Rungs.lean | 132 |
   | Lemma 1.1(5) | "`Nonempty (X → U)`, i.e. U ≠ ∅ or X = ∅" | standard fact, not a Lean statement: the Lean statements assume `Nonempty (X → U)` itself. If `U` is nonempty, a constant map exists; if `X` is empty, the empty map exists; if `X` is nonempty and a map exists, its value at a point of `X` lies in `U` | — | — |
   | D3 | `CL(S)` ⇔ some `κ_f` satisfies (4)–(6) on `S` for `P[S]` (with `Nonempty (X → U)`) | `MPC.cl_iff_exists_terminalLaw` | Terminal/Reached.lean | 225 |
   | D4 | "Every policy has J > −∞" | `MPC.RobustProblem.Policy.bot_lt_J` | Robust/Policies.lean | 106 |
   | D4 | "the first input of π = node u σ is u" | `MPC.RobustProblem.Policy.firstInput_node` | Robust/Policies.lean | 86 |
   | D5.3 | "Every G has a DNF presentation: the minterms of G form one" | `MPC.DualRail.exists_presentation` | Robust/DualRail.lean | 119 |

3. **Parts that are not Lean targets.**

   (a) Parts that the spec marks as outside the Lean development, with the spec's reason:

   | Spec | Part | Spec's reason |
   |---|---|---|
   | 3.6 | the LeanMPC paper writes Example 1 with `U = [0,1/4]` and `Z = X × U` | "Remark, not a Lean target" |
   | D5.1 | Theorem 5 is Theorem 4 with `ℓ ≡ 0`, `V_f ≡ 0`, finite `X` and finite disturbance sets | "Remark (not a Lean target)" |
   | 5.4 | complexity classification (PSPACE-completeness; polynomial time for nominal systems) | "Only 5.4a–5.4c are Lean targets. The complexity classification itself is outside the Lean development, since Mathlib provides no space-bounded complexity classes" |
   | 5.5(c) | `N^r_S ≤ (n−1)² + 2` for nominal systems with `N^r_S < ∞` (hypothesis added in revision 7, amendment A-3) | "Classical; cited, outside the Lean development" (Heap–Lynn 1964; Schwarz 1970) |
   | D6.4 | the flow as the solution of `ż = 2πi(1 + u(t)) z` | "Remark, not a Lean target" (revision 6) |

   (b) Explanatory or informative sentences that state no claim used by a Lean target. They are
   not marked in the spec and have no Lean counterpart:

   | Spec | Sentence | Classification |
   |---|---|---|
   | D0.6 | "WTC_1 is the weak terminal condition of the LeanMPC paper" | a name |
   | D2 | the *Interpretation* paragraph (computation delay, ε-optimal solver) | explanation |
   | D6.1 | "which avoids dependent types indexed by durations" | design comment |
   | D6.4 | "identified with the plane ℝ²" | explanation |
   | D6.4 | "(a closed sector)" | description of `X_f`; closedness is used by no statement, and `X_f` itself is defined literally (`Rot.sector`) |
   | §10 | "Reference values for 3.6(a): q_2 ≈ 0.9571067811, q_3 ≈ 1.2390997641, q_∞ ≈ 1.322350151" | informative values; the Lean targets of 3.6(a) characterise `q_N` and `q_∞` exactly. The Reviewer recomputed them (`docs/REVIEW_M9.md`, M9-3); they agree up to truncation in the last digit |

## Reviewer record

Reviews are written by the Reviewer in separate files (spec §13, revision 4); this section only
links them and lists how each finding was resolved.

**M1 and M2:** `docs/REVIEW_M1_M2.md`. Findings and resolutions:

- **R-1:** D-1 and D-2 are recorded as spec amendments A-1 and A-2 (spec revision 2), and docs and
  docstrings were updated.
- **R-2:** added `rep_iff_of_le`; cited in note 13.
- **R-3:** the four cited equivalence lemmas (and `rep_iff_of_le`) were added to `auditSupport`.
- **R-4:** the finite case of Lemma 1.1(5) is the endpoint `terminalLaw_of_wtc_of_finite`
  (revision 3).
- **R-5:** the controls follow the §13 plan of revision 3 (C1.1–C1.4 and C2.1 in M4).
- **R-6:** the VALIDATION wording was fixed.

**M3:** `docs/REVIEW_M3.md`. Findings and resolutions:

- **M3-1:** `Policy.J_leaf`, `Policy.J_node`, `Policy.firstInput_node`, `ereal_coe_sub_add`,
  `ereal_sub_add_le_sub_add`, `Controls.ERState` and `Controls.ER2State` were added to
  `auditSupport`.
- **M3-2:** spec revision 4 lists the D3 remark (`cl_iff_exists_terminalLaw`) and the D4 bound
  (`RobustProblem.Policy.bot_lt_J`) as endpoints. Both are endpoints in this map and in
  `auditEndpoints`, and VALIDATION counts them as endpoints.
- **M3-3:** the module docstring of `Committed.lean` now cites `rep_iff_of_le` and
  `mem_warmClass_iff_of_le`.
- **M3-4 (resolved by spec revision 4):** §10 no longer prescribes `decide`; it may be used where
  the definitions involved are computable. C4.1 and C4.2 stand as proved.
- **M3-5:** the implementer-written M1, M2 and M3 records were removed. This section now only links
  the review files.

**M4:** `docs/REVIEW_M4.md`. Findings and resolutions:

- **M4-1:** note 18 now lists the multi-part items of M4 (conjunctions 1.1(ii), 1.1(iii),
  1.5(ii), 1.5(iii); split items 1.1(i), 1.4(i), 1.4(ii), 1.5(i)).
- **M4-2:** CLAUDE.md: the milestone heading cites revision 4, the M3 row links
  `docs/REVIEW_M3.md`, and the hard rules are numbered 1–11 in order.

**M5:** `docs/REVIEW_M5.md`. Findings and resolutions:

- **M5-1:** `Digraph.mem_feasible_succ_of_loop` and `Digraph.Cycle.mem_reach` were added to
  `auditSupport`.
- **M5-2:** note 35 now gives `M = i + (β_i − 1)` for `β_i < ∞` and `M = i` for `β_i = ∞`; the
  C1.4 row of the definitions table follows the C1.3 row.
- **M5-3 (accepted by the Leader):** 1.4(iii) stays in Ladder/Realisation.lean; spec revision 5
  places it there (note 34).

**M6:** `docs/REVIEW_M6.md`. Findings and resolutions:

- **M6-1:** the docs, CLAUDE.md, README and the Controls.lean docstring cite spec revision 5; the
  1.4(iii) row, note 34 and the M5-3 resolution say that revision 5 places 1.4(iii) in
  Ladder/Realisation; note 36 quotes the revision 5 wording of the 3.6 remark; the M7 row of
  CLAUDE.md includes the presentations of D5.3.
- **M6-2:** `q_strictMono` is labelled "stronger (also `q_0 < q_1`; note 37)".

**M7:** `docs/REVIEW_M7.md`. Findings and resolutions:

- **M7-1:** the M7 table and note 40 record that the complexity classification of 5.4 and
  Theorem 5.5(c) are not Lean targets.
- **M7-2:** the pipes in `\|R\|` and `\|T\|` are escaped; the D5.3 definitions row lists
  `DualRail.succSets`.
- **M7-3 (accepted; spec revision 6, §12.4):** the three stronger endpoint groups are labelled
  "stronger" with the one step that gives the item (note 46).

**M8:** `docs/REVIEW_M8.md`. Findings and resolutions:

- **M8-1:** the 35 cited declarations were added to `auditSupport`. The rule is now mechanical:
  the second check of `scripts/Audit.lean` reads this file and fails if a declaration of the
  library that it names (in backticks) is not in the audit lists; the `MPC.Problem.*_snoc`
  wildcard row lists its six declarations explicitly.
- **M8-2:** the rows of C5.1–C5.3 are back in the M7 table.
- **M8-3:** README's endpoint summary table, with the stale Controls row, was removed when the
  README was rewritten in M9; the README's layout table lists the 13 controls (C1.1–C6.1).

**M9:** `docs/REVIEW_M9.md`. Findings and resolutions (no statement or proof was changed):

- **M9-1:** the 3.2 row labels `gamma_attained_of_finite` "stronger" and names the step
  (specialise `y` to `S ∩ R`); note 46 lists five declarations in four groups.
- **M9-2:** README states exactly what is proved in Lean and what is not (the complexity
  classification of 5.4, 5.5(c), the remarks); the sampling-paradox sentence, the hypotheses of
  Theorem 2, "all definitions of D0–D6" and Python 3 are fixed.
- **M9-3:** the four sentences are placed in the coverage section: the D1.2 truncation and the
  Lemma 1.1(5) "i.e." in group 2; "(a closed sector)" and the §10 reference values in group 3(b).
- **M9-4:** the coverage check of `scripts/Audit.lean` parses code spans over the whole file,
  reads every identifier inside each span, and fails on any name that is neither a library
  declaration nor in the allowlist `scripts/map_allowlist.txt`; `MPC.`-qualified names must
  resolve. The review's tests B, C and D now fail (VALIDATION.md).
- **M9-5:** `scripts/check_items.py` holds the full list of rows of the endpoint tables and the
  coverage tables and fails if any row is missing or unexpected; tested by removing rows.
- **M9-6:** the M8-3 resolution above is corrected.
