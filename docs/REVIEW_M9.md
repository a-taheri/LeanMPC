# Review of milestone M9: final review of the whole project

Reviewer report (spec §13, role *Reviewer*), 2026-12-10.

**Scope.** This is the final review. It covers the whole project from the beginning, not only what M9 changed:
1. every endpoint of M1–M8, compared afresh with the revision 6 text, together with the definitions it rests on, every representation note with its equivalence lemma, and every control against its row of §10;
2. the M9 work: the fixes for M8-1 to M8-3, the coverage check of `scripts/Audit.lean`, `scripts/check_items.py`, and the new coverage section of THEOREM_MAP;
3. an independent clean build from a copy of the repository without `.lake`, following README.md;
4. README.md as a document for an outside reader;
5. each acceptance criterion of §12, with its evidence.

**Reference.** `MPC_Six_Theorems_Lean_Spec.md`, "Version 2026-12-09, revision 6" (spec:3): 526 lines, 38 491 bytes, modified 2026-12-09 20:06:08, unchanged since the M8 review. "spec:N" means line N of that file. Lean file paths are relative to `LeanMPCTheorems/`.

**State reviewed.** No Lean source changed after the M8 review. The list of library declarations is byte-identical to the one taken then. M9 changed `scripts/Audit.lean`, the new `scripts/check_items.py`, `docs/THEOREM_MAP.md`, `docs/VALIDATION.md`, `README.md` and `CLAUDE.md`.

**Constraints.** The reviewer changed no existing file of the repository.
- Every Lean check ran from scratch files outside the repository. They contain `#check`, `#print`, `#print axioms` and read-only `run_cmd` listings (`ReviewM9.lean` to `ReviewM9d.lean`).
- The clean build and the negative tests ran in a copy of the repository in the reviewer's temporary directory. The negative tests changed only that copy: one appended line or deleted row of its THEOREM_MAP, or a modified copy `scripts/Audit_t.lean`. A byte comparison confirmed the restore after each test (§4.2).

---

## 1. Verdict

| Check | Result |
|---|---|
| Endpoints (item 1) | All 116 endpoints were compared afresh with revision 6: 111 state their item exactly, and 5 are stronger by one step. 4 of the 5 are labelled "stronger" with their step. `gamma_attained_of_finite` (3.2 remark) is stronger but labelled "exact" (**M9-1**). No hypothesis is missing or added, and no quantifier or conclusion differs (§3.1). |
| Definitions (item 1) | All definitions of D0–D6 and of the example and control systems match the spec, including the recursion equations of `φ_N`, `Adm_N`, `J_N`, `R_b`, `J` of policies and `q_N` (§3.2). |
| Representation notes 1–50 (item 1) | Each one has a proved equivalence lemma or needs none. All lemmas cited elaborate with the stated content (§3.3). |
| Controls (item 1) | All 13 controls state exactly the facts of their §10 rows, about systems that match the rows (§3.4). |
| Fixes M8-1 to M8-3 (item 2) | All three are done. The record of M8-3 describes a README row that no longer exists (**M9-6**, nit). |
| Coverage check of `Audit.lean` (item 2) | It fails, as it should, when a named declaration is unaudited, when a cited entry is removed, on a duplicate, and on a `sorry`. It does not read names inside longer code spans or after a span that crosses a line break, and it does not detect names that resolve to nothing (**M9-4**). In today's THEOREM_MAP none of these gaps hides an unaudited declaration (§4.2). |
| `check_items.py` (item 2) | Its 81 labels cover every numbered item and sub-part of Lemma 0, Lemma 1.1 and Theorems 1–6, the claims of D0.2, D3, D4 and D5.3, and the 13 controls. It does not cover the other claims inside definitions or the non-target labels, and it cannot see a missing sub-part row of a multi-row item (**M9-5**, nit) (§4.3). |
| Coverage section of THEOREM_MAP (item 2) | Groups 1–3 are correct, and the list of parts that are not Lean targets is complete. Four sentences of the spec are in none of the groups (**M9-3**) (§4.4). |
| Clean build (item 3) | Every step of README.md works as written in a fresh copy without `.lake`: `lake exe cache get` (exit 0), `lake build` (5572 jobs, exit 0, no warning), the audit and the item check. The audit output is byte-identical to the repository's (§5). |
| README.md (item 4) | Accurate in most places, but it overstates in two places: "a complete formalization of six theorems" and "every statement is proved", although parts of Theorem 5 are outside the Lean development; and the "sampling paradox" sentence. It is imprecise in three more (**M9-2**) (§6). |
| Acceptance criteria §12 (item 5) | Criteria 1, 2, 3, 5 and 6 are met. Criterion 4 is met for every statement, but one "stronger" label is missing (M9-1). Criterion 7 is met for M1–M8; the findings of this review still need their resolution (§7). |
| Axioms | All 1 307 constants of the library's modules, auxiliary and compiler-generated ones included, use only `propext`, `Classical.choice` and `Quot.sound` (§8). |
| M1–M8 regression | All seven earlier scratch files (`ReviewAxioms`, `ReviewM3` … `ReviewM8`) give byte-identical output (§8). |
| THEOREM_MAP file/line entries | All 418 table entries, the 12 entries of the new coverage table, and the prose references are correct (§9). |

**Final verdict (details in §11).** The Lean development meets the specification: every Lean target of revision 6 is proved, with the spec's statements, definitions and axioms. No statement, definition or proof needs to change. Two acceptance criteria are open on documentation only:
- §12.4, the "stronger" label of one endpoint (M9-1);
- §12.7, the resolution of this review's findings.

## 2. Findings

| # | Severity | Summary |
|---|---|---|
| M9-1 | Minor (§12.4 labelling) | `gamma_attained_of_finite` is stronger than its item but labelled "exact"; note 46 and README count three stronger endpoint groups instead of four. |
| M9-2 | Minor (README accuracy) | README.md claims a complete formalization and that "every statement is proved", although parts of Theorem 5 are outside the Lean development. The sampling-paradox sentence is ambiguous, and three statements are imprecise. |
| M9-3 | Minor (coverage section) | Four sentences of the spec are mapped in none of the three groups, although THEOREM_MAP.md:533 says every item is mapped. |
| M9-4 | Minor (check robustness) | The coverage check of `Audit.lean` misses three kinds of citation (names inside longer code spans, spans across a line break, names that resolve to nothing). Nothing is missed today. |
| M9-5 | Nit (check scope) | `check_items.py` checks labels only, by prefix, and only in the endpoint tables. |
| M9-6 | Nit (documentation) | The resolution of M8-3 (THEOREM_MAP.md:640) describes a README row that was removed. |

### M9-1. One stronger endpoint is labelled "exact"

- **Item.** Spec:238, Theorem 3.2: "Suppose that inf Γ_S(y) is attained for every y ∈ S ∩ R with Γ_S(y) ≠ ∅; this holds in particular when U is finite." The claim is: if `U` is finite, then for every `y ∈ S ∩ R` with `Γ_S(y) ≠ ∅`, the infimum is attained.
- **Endpoint.** `MPC.gamma_attained_of_finite` (Terminal/Reached.lean:215) : `∀ P [Finite U] (S : Set X) (y : X), P.Gamma S y ≠ ∅ → InfAttained (P.Gamma S y)`. It holds for every `y`, not only for `y ∈ S ∩ R`. So it is strictly stronger, in the same way as the 2.3 remark lemmas, which are labelled "stronger" (THEOREM_MAP.md:68).
- **Label.** THEOREM_MAP.md:75 says "exact", and note 46 (:447–453) lists three stronger groups without this one. README.md:123 says "Three endpoints are slightly stronger". My M1–M2 review also called it exact (REVIEW_M1_M2.md:169); that was a reviewer error.
- **Step.** `fun y _ => gamma_attained_of_finite P S y`, which ignores the hypothesis `y ∈ S ∩ R`. This is one step of the kind §12.4 allows. The item is proved.
- **Recommendation (Prover).**
  - THEOREM_MAP.md:75: "stronger: for every `y`, not only `y ∈ S ∩ R`; step: specialise `y` to the elements of `S ∩ R` (note 46)".
  - Add the group to note 46 ("four endpoint groups").
  - README.md:123: write "five declarations in four groups" (two for the 2.3 remark), or drop the count.

### M9-2. README.md overstates what is proved

The README is the entry point for an outside reader (§6 gives the full check). Two claims are overstated:
- **"Complete" and "every statement".** README.md:3 says "A complete Lean 4 / Mathlib formalization of six theorems", and README.md:5 says "Every statement is proved".
  - Theorem 5 of the spec includes the complexity classification of 5.4 (PSPACE-completeness, polynomial time for nominal systems; spec:337) and 5.5(c) (spec:352). The spec puts both outside the Lean development (spec:348, 352).
  - Three remarks are also not Lean targets (spec:244, 314, 396).
  - The README never says so: only its documents table mentions "the parts that are not Lean targets" (README.md:80).
  - **Recommendation:** "Every Lean target of the specification is proved"; add one sentence that names the parts the spec keeps outside the Lean development.
- **Sampling paradox.** README.md:30–32: "a rotation example where shifting by one sampling period fails and shifting by integer periods succeeds".
  - Theorem 6.4 says that `SH(T,m)` holds for every integer duration `m ≥ 1` and `T ≥ m`, and that `SH(T,δ)` fails when `δ ∉ D_ε` and `T < T_c`.
  - "Integer periods" can be read as integer multiples of the sampling period. That reading is false. With `ε = 1/100`, `δ = 1/2` and `k = 3`, `kδ = 3/2 ∉ D_ε`, because the intervals for `m = 1` and `m = 2` are `[0.9901, 1.0101]` and `[1.9802, 2.0202]`. So `SH(T, 3/2)` fails for `T < T_c` by 6.4(b).
  - The failure also needs `T < T_c`, which the sentence omits.
  - **Recommendation:** for example, "shifting by `δ = 1/2` fails for every horizon `T < T_c`, while shifting by any integer duration `m ≥ 1` succeeds".

Three statements are imprecise:
- **Theorem 2.** README.md:19–21 says "This gives descent, summability and existence of `b`-warm ε-sequences". Summability needs `ℓ ≥ 0`, `V_f ≥ 0` and a summable `ε` (2.2). Existence needs `V_{a+1} > −∞` on `R_b` (2.3).
  - **Recommendation:** add "under the hypotheses of 2.2 and 2.3".
- **"The definitions".** README.md:62 says the 326 supporting declarations are "the definitions and every declaration that THEOREM_MAP cites". Seven hand-written auxiliary definitions are not listed: `Counter.ps`, `Example1.seq`, `E1.State.ofNat`, `Rot.nil`, `Rot.const`, `Rot.left` and `Rot.right`. They are not spec definitions, and their axioms are covered through the endpoints (§8).
  - **Recommendation:** write "all definitions of D0–D6", as VALIDATION.md:118 does.
- **Python.** README.md:57 runs `python scripts/check_items.py`, but the Toolchain section (README.md:36–40) does not mention Python 3.

### M9-3. Four sentences of the spec are not in the coverage section

THEOREM_MAP.md:533 says "Every item of spec revision 6 is mapped, in three groups". These sentences are in none of the groups: not among the claims (:542–552), not among the non-targets (:556–562), and not among the explanatory sentences (:564–567).

| Spec | Sentence | Reviewer's note |
|---|---|---|
| spec:155 (D1.2) | "The subtraction is truncated in ℕ∞, so 0 − 1 = 0." | `IsAdmissibleProfile` uses the truncated subtraction of `ℕ∞` (Ladder/Rungs.lean:115), where `0 − 1 = 0` holds. A one-line mention suffices. |
| spec:168 (Lemma 1.1(5)) | "`Nonempty (X → U)`, i.e. U ≠ ∅ or X = ∅" | An "i.e." equivalence. It is true classically, but no lemma or note records it. |
| spec:397 (D6.4) | "(a closed sector)" | It describes `X_f`. Either mark it explanatory, like "identified with the plane ℝ²", or prove that `sector a` is closed. |
| spec:437 (§10) | "Reference values for 3.6(a): q_2 ≈ 0.9571067811, q_3 ≈ 1.2390997641, q_∞ ≈ 1.322350151" | Informative values. The reviewer recomputed them in floating point: `q_2 = 0.9571067812`, `q_3 = 1.2390997642`, `q_∞ = 1.322350151`, which agree up to truncation in the last digit. |

- **Recommendation (Prover).** Add the four sentences to group 2 or group 3. Classify the first, third and fourth as explanatory or informative. Prove the second or record it as a standard fact.

### M9-4. The coverage check of `Audit.lean` misses three kinds of citation

- **How the check reads THEOREM_MAP.** `backtickIdents` (scripts/Audit.lean:270–280) splits each line at backticks and keeps only tokens that are identifiers in full. Then `tokenComponents` and a suffix match resolve each token (:283–315).
- **Three blind spots,** each shown by a negative test on the scratch copy (§4.2):
  1. **Names inside longer code spans are not read.** Test C: `` `Rot.nil hε` `` passes. Today, 32 library names occur only inside such spans, for example `q_strictMono` in `` `q_strictMono (Nat.lt_succ_self N)` `` (THEOREM_MAP.md:452) and `finalState_eq_prefixState` at :276. All of them are audited.
  2. **Spans that cross a line break flip the parity.** The check splits per line, so on the line after such a span the inside and outside of backticks are swapped. Test D passes, although `` `MPC.Rot.nil` `` follows such a span. THEOREM_MAP.md:329–330 (note 22) has one such span; on line 330 the tokens `EReal` and `J` are not read. Every declaration ending in `J` is audited, so nothing is missed.
  3. **Names that resolve to nothing pass.** Test B: `` `MPC.Rot.sh_nat_typo` `` passes. A misspelled or stale fully qualified name would go unnoticed. Today no `MPC.`-qualified token is unresolved.
- **Impact.** None today. An independent resolver over all words in all code spans finds no cited declaration outside the audit lists, apart from the two constructors of the audited `Rot.Cost` (§4.2). README.md:66–68 and VALIDATION.md:107–112 describe the check correctly ("every identifier written in backticks"). But it does not establish "every declaration that THEOREM_MAP cites" by construction.
- **Recommendation (Prover).** Parse code spans over the whole file instead of per line, or forbid spans that cross a line break. Also scan identifier-like words inside longer spans. Fail on `MPC.`-qualified tokens that resolve to nothing.

### M9-5. `check_items.py` checks labels only, and only in the endpoint tables

- **Hard-coded list.** The script has a fixed list of 81 labels (scripts/check_items.py:7–24); it does not read the spec. My comparison with the spec (§4.3) shows that the list contains every numbered item and lettered or roman sub-part of Lemma 0, Lemma 1.1 and Theorems 1–6, the claims of D0.2, D3, D4 and D5.3, the row "5.4, complexity classification", and the 13 controls. It does not contain:
  - the claims of D0.7 (two), D0.8, D1.2 and the D4 first-input claim, which are in the coverage table (THEOREM_MAP.md:545–551) but not in the endpoint tables, so the script never reads them (test J);
  - the labels 5.5(c), the 3.6 remark, the D5.1 remark and the D6.4 ODE remark.
- **Prefix matching.** A label is satisfied by any row that begins with it (:29–31), so a missing sub-part row of a multi-row item goes unnoticed. Test I deleted the row "4.2, deterministic case: `RS_N ⇔ S_N(P_g)`", and the check still passed.
- **The docs describe it correctly.** README.md:69–71 and THEOREM_MAP.md:537–538 describe the scope accurately.
- **Recommendation (optional).** Extend the script to the coverage table, or name its scope "item labels" wherever it is cited as evidence for full coverage.

### M9-6. The record of M8-3 describes a removed row

- THEOREM_MAP.md:640 reads "M8-3: README's Controls row reads 'proved', with the controls in numeric order". The README no longer has the endpoint summary table that contained that row. The controls are now named only in the layout table (README.md:108: "the 13 control examples of spec §10 (C1.1–C6.1)").
- So the stale sentence is gone, and the finding is resolved, but not in the way recorded.
- **Recommendation:** "M8-3: the README's endpoint summary table, with the stale Controls row, was removed; README.md:108 lists the 13 controls".

## 3. Item 1: the whole development against revision 6

### 3.1 Endpoints

**Method.** `#check @name` was run on all 116 endpoints (ReviewM9.lean). Binder types that the default printer hides were shown with `pp.funBinderTypes` (ReviewM9b.lean), for example the type of `π′` in `RS_N` and in 4.4(iii). Each type was compared clause by clause with the spec text quoted on the left.

| Spec | Declarations | Verdict |
|---|---|---|
| D0.2 explicit form (spec:109–111) | `Problem.adm_iff_explicit`, `cost_eq_explicit` | exact |
| Lemma 0(a)–(c) (spec:135–141) | `adm_append_iff`, `cost_append` (with "in that case"), `Problem.value_succ`, `reach_succ_subset`, `mem_reach_iff` | exact |
| Lemma 1.1(1)–(3) (spec:162–164) | `rung_succ_right`, `rung_shift`, `trueRungs_isUpSet` | exact |
| Lemma 1.1(4) (spec:165–167) | `rung_iff_shiftProp` (`[NeZero N]`), `rung_zero_iff_wtc`, `rung_diag_iff` (`N ∈ ℕ`) | exact |
| Lemma 1.1(5) (spec:168) | `wtc_of_terminalLaw`; `terminalLaw_of_wtc_of_attained` (with `Nonempty (X → U)`, revision 2); `terminalLaw_of_wtc_of_finite` (`[Finite U] [Nonempty U]`) | exact |
| 1.1(i)–(iii) (spec:171–173) | `profile_admissible`, `trueRungs_eq_ofProfile`, `ofProfile_profileOf`, `profileOf_ofProfile` | exact |
| 1.2, 1.3, 1.4(iii) (spec:175–185) | `realisation`, `rung_implication_iff` (`TFAE`; (ii) over `Type`), `onset_pair_realised` (`∃ (V : Type) (_ : Fintype V) E T`) | exact |
| 1.4(i), (ii), (iv) (spec:183–186) | `onsetS_le_onsetT`, `onsetS_eq_one_iff`, `shiftProp_iff_onsetS_le`, `wtc_iff_onsetT_le` (`1 ≤ N`), `Digraph.wtc_iff_terminalLaw` (`[Fintype V]`) | exact |
| 1.5(i)–(iv) (spec:188–192) | `E1.trueRungs`, `E1.onsets`, `E1.no_terminalLaw`, `E1.feasibleSets`, `onsetS_of_unique` | exact |
| 2.1, 2.2 (spec:210–218) | `committed_iff`, `warm_descent`, `warm_summable` (horizon `b + a`, `[NeZero b]`; `IsWarmSeq` contains `∀ k, 0 < ε k`) | exact |
| 2.3, 2.4 (spec:219–220) | `warm_exists`, `committed_converse` | exact |
| 2.3 remark (spec:219) | `value_bot_lt_of_nonneg`, `value_bot_lt_of_finite` | stronger, labelled; one step (REVIEW_M8 §6.1) |
| 2.5, 2.6 (spec:221–224) | `warmClass_antitone`, `warmValue_mono`, `rung_committed_mono` (`1 ≤ b′ ≤ b ≤ N`), `rep_one_iff`, `rep_full_iff` (`[NeZero N]`) | exact |
| 3.1–3.5 (spec:237–243) | `reachedTerminal_eq`, `cl_imp_wtc`, `wtc_iff_inter_reach`, `wtc_iff_cl_inter_reach`, `wtcFamily_sUnion`, `clFamily_sUnion`, `largest_terminal_mono`, `noGain_of_attained`, `gapExample` | exact |
| 3.2 remark (spec:238) | `gamma_attained_of_finite` | **stronger, labelled "exact" (M9-1)** |
| D3 remark (spec:233) | `cl_iff_exists_terminalLaw` (with `Nonempty (X → U)`, revision 2) | exact |
| 3.6(a) (spec:245) | `Example1.reach_eq`, `feasible_eq`, `q_tendsto`, `iUnion_feasible` | exact |
| 3.6(a), "strictly increasing" | `Example1.q_strictMono` | stronger, labelled; one step |
| 3.6(b), (c) (spec:246–247) | `Example1.classical`, `zero_unique_optimal`, `closedLoop` (`N = M + 1`, `3 ≤ M`) | exact |
| D4, `J > −∞` (spec:276) | `RobustProblem.Policy.bot_lt_J` | exact |
| 4.0–4.3 (spec:285–288) | `Robust.value_succ`, `rs_iff_sigma`, `pointwise_imp_sigma`, `sigma_iff_pointwise_of_det`, `rs_iff_shiftProp_of_det`, `sigma_chain`, `rs_succ` (`[NeZero N]`) | exact |
| 4.4(i)–(iii), 4.5 (spec:289–297) | `closedLoop_exists`, `closedLoop_bound`, `closedLoop_converse` (`π₁ : Policy N (f x₀ u₀ w₀)`), `sigma_iff_rsf` | exact |
| 5.1–5.4a (spec:334–338) | `FinRobust.rsf_succ`, `rsf_iff_eventuallyConst`, `onset_le_two_pow`, `Counter.orbit`, `Counter.onset`, `FinRobust.cpre_iff_monotone`, `decision_criterion` | exact |
| D5.3 presentations, 5.4b (spec:327, 339–342) | `DualRail.exists_presentation`, `cpre_enc`, `orbit`, `rsf_iff` (`[NeZero m]`) | exact |
| 5.4c (spec:343–346) | `Nominal.Y_succ`, `Nominal.rsf_iff` | exact |
| 5.4c, unions | `Nominal.preR_sUnion` | stronger, labelled; one step |
| 5.5(a), (b) (spec:350–351) | `Nominal.onset_le_two_pow`, `Wielandt.onset` (`2 ≤ n`) | exact |
| 6.0–6.5 (spec:402–413) | `CT.value_add`, `reach_add_subset`, `diag_shift`, `diag_mono`, `sh_iff`, `sh_mono`, `sh_mul`, `sh_of_terminal` (`0 < δ ≤ T`), `Rot.sh_nat`, `not_sh`, `sh_iff` (`0 < ε < 1`, `0 < a < 1`) | exact |
| Controls (spec:423–435) | `Controls.C1_1` … `C6_1` | exact (§3.4) |

**Counts.** There are 116 endpoints: the 100 §11 names, the 13 controls and the 3 remark declarations. 111 are exact. 5 are stronger, and each gives its item in one step (REVIEW_M8 §6.1, and M9-1 above); 4 of the 5 are labelled.

**Extra hypotheses (§13 rule 2).** Every class argument of an endpoint is one that the spec states:
- `Nonempty (X → U)` (revision 2);
- `[Finite U] [Nonempty U]` ("finite and nonempty");
- `[Finite U]` in the two remarks;
- `[Fintype V]` ("finite digraph problem");
- `[Fintype X] [DecidableEq X]`, from the D5.1 code block.

There are no sign, continuity or compactness hypotheses beyond the spec's.

**Docstrings (§13 rule 4).** A script printed the docstring above each of the 116 endpoints. Every one names its item, for example `/-- Theorem 6.4(c): … -/`, and every declaration sits on the line that THEOREM_MAP gives.

### 3.2 Definitions

**Method.** `#print` was run on every definition of D0–D6 and of the example and control systems (ReviewM9.lean). The equation lemmas of the recursive definitions were checked with `#check` (ReviewM9b.lean).

| Spec | Lean | Verdict |
|---|---|---|
| D0.1 (spec:93–101) | `structure Problem` with `f`, `Z`, `ℓ`, `Vf`, `Xf` | match |
| D0.2 (spec:103–107) | `finalState.eq_1/eq_2`: `φ_0 = x`, `φ_{N+1}(x,u) = φ_N(f(x,u 0), Fin.tail u)`; `Adm.eq_1/eq_2`: `x ∈ X_f`, `(x,u 0) ∈ Z ∧ Adm_N(…)`; `cost.eq_1/eq_2`: `V_f x`, `ℓ(x,u 0) + J_N(…)`; `admSet`, `value := ⨅ u ∈ A_N(x), ↑(J_N x u)`, `feasible := {x \| A_N(x) ≠ ∅}` | match |
| D0.2 prefix states (spec:109) | `prefixState.eq_1/eq_2`: `s_0 = x`, `s_{b+1} = f(s_b, u_b)` for `b < N`, and `s_{b+1} = s_b` beyond `N` | match on `i ≤ N` (note 4) |
| D0.3 (spec:113) | `reach.eq_1`: `R_0 = univ`; `reach.eq_2`: `R_{b+1} = {f(x,u) : x ∈ R_b, (x,u) ∈ Z}`; `R := reach 1` | match |
| D0.4–D0.6 (spec:115–122) | `TerminalLawAt` is (4) ∧ (5) ∧ (6); `TerminalLaw`; `ShiftProp N` (`[NeZero N]`); `WTC N` | match |
| D0.7 (spec:124–126) | `IsFeasibilityOnly`, `feasibilityOnly`, `StrongFeasible := feasibilityOnly.ShiftProp N`; `Digraph.problem V E T` (`[Fintype V]`, `f x u = u`, `Z = {p \| E p.1 p.2}`, `ℓ ≡ 0`, `V_f ≡ 0`, `X_f = T`) | match |
| D0.8 (spec:128–132) | `shiftedPlan M κf x u := Fin.snoc (Fin.tail u) (κf (φ_{M+1}(x,u)))`; `IsClosedLoop` | match (`N = M + 1`, note 2) |
| D1.1–D1.3 (spec:147–159) | `Rung`, `Omega`, `trueRungs` (`Λ(p.1, p.2 − p.1)` on `Ω`), `IsUpSet` (includes `S ⊆ Ω`), `principalUpSet`, `profile := ⨅ b, ⨅ (_ : Λ(a,b)), ↑b`, `IsAdmissibleProfile` (truncated `ℕ∞` subtraction), `ofProfile`, `profileOf`, `rhoOf` (into `WithTop ℤ`), `onsetS`, `onsetT` | match |
| "attained" (spec:168, 231) | `InfAttained A := ∃ c ∈ A, ↑c = ⨅ c' ∈ A, ↑c'` | match (note 10) |
| D2 (spec:198–205) | `Rep`, `warmClass`, `warmValue`, `IsWarmSeq`; the index guard `i + 1 < N` (note 13); `IsWarmSeq` begins with `∀ k, 0 < ε k` | match |
| D3 (spec:230–234) | `withTerminal`, `Gamma`, `WTCSet` (`⨅` in `EReal`), `CL`, `wtcFamily`, `clFamily`, `wStar`, `cStar` | match |
| 3.5 (spec:241) | `GapExample.problem`: `Fin 1`, `U = ℝ`, `f ≡ 0`, `Z = {(0,u) : u > 0}`, `ℓ(0,u) = u`, `V_f ≡ 0` | match |
| 3.6 (spec:244, 247) | `Example1.problem`; `q.eq_1`: `q 0 = 0`; `q.eq_2`: `q (n+1) = 1/4 + √√(q n)`; `q_one`: `q 1 = 1/4`; `qInf := ⨆ n, q n`; `pPlan N i` is `0` for `i + 3 < N`, `1/4` for the next two indices and `(17/256)^4` last | match (note 37) |
| D4 (spec:253–282) | `RobustProblem` (with `Wne`); `Policy` (`leaf`, `node`); `J_leaf`: `↑(V_f x)`; `J_node`: `↑(ℓ x u) + ⨆ w, ⨆ (hw : w ∈ W(x,u)), J(σ w hw)`; `firstInput_node`; `value := ⨅ π, J π`; `feasible`; `Succ := f x u '' W(x,u)`; `Rr`; `RS` (`π′ : Policy N (f x π.firstInput w)`); `SigmaCond`, `Pointwise`, `RSF` (`N − 1`), `IsDisturbanceRule`, `detProblem` | match |
| D5.1 (spec:303–313) | `FinRobust` (`succ`, `ne`, `Xf`); `cpre`; `feas N := cpre^[N] Xf`; `RSF`; `onset`; `IsNominal`; `R`; `Y := feas N ∩ R`; `preR` | match |
| D5.2 (spec:316–319) | `Counter.enc`; `Counter.ps k J := {(j,true) : j ∈ J}`; `succSets` (the three resp. two families of the spec); `system` (`X_f = enc 0`, `[NeZero k]`) | match |
| D5.3 (spec:321–331) | `Term`, `Sat`, `Presentation` (`A ∪ B ≠ ∅` for every term, `pos_iff`, `neg_iff`), `minterm`, `rails`, `enc`, `succSets`, `system` (`X_f = enc b₀`) | match |
| 5.5(b) (spec:351) | `Wielandt.system n hn`: `succ i = {{i+1}}` for `i + 1 < n`, `{{0},{1}}` for `i = n − 1`, `X_f = {0}` | match |
| D6.1–D6.4 (spec:358–399) | `CTSystem` (the 18 fields), `admSet`, `J`, `value`, `reach`, `SH`, `Diag`; ROT: `Signal`, `app`, `e`, `flow`, `sector`, `Cost`, `cost`, `system`, `Tc`, `D` | match (REVIEW_M8 §4) |

### 3.3 Representation notes 1–50

All 50 notes (THEOREM_MAP.md:263–476) were re-read against the declarations.
- **Notes with equivalence lemmas.** Each lemma elaborates with the content the note states (ReviewM9b.lean):
  - `neZero_iff_one_le` (note 1);
  - `prefixState_zero`, `prefixState_succ_of_lt`, `finalState_eq_prefixState` (4);
  - `cost_append_eq` (5);
  - `mem_feasible_iff` (6);
  - `Digraph.adm_iff_walk` (7);
  - `feasibilityOnly_eq_self` (8);
  - `infAttained_iff` (10);
  - `rhoOf_eq_neg_one_iff`, `rhoOf_add_one`, `rhoOf_injective` (11);
  - `rep_iff_of_le`, `mem_warmClass_iff_of_le` (13);
  - `rep_iff_warmValue_le` (15);
  - `rs_succ_iff`, `Policy.exists_eq_node` (20);
  - `exists_forall_eq_iff_nonempty_unique` (30);
  - `feas_zero`, `feas_succ` (40);
  - `Counter.mem_enc` (41);
  - `Rot.mem_D_iff` (49).
- **Notes without a lemma.** The other notes are literal readings or naming choices that need no lemma. Examples: `[NeZero N]` versus `M + 1`, `Fin N` indices, `ℝ≥0` durations, `k : ℕ` for "integer `k ≥ 1`", Sigma-type starts in 4.4(i), and the `Type` universe in 1.2 and 1.3.
- **Note 46** is correct for its three groups. It lacks the group of M9-1.

### 3.4 Controls against §10

Each system was printed, and each fact was compared with the row.

| Control | System (spec row) | Facts | Verdict |
|---|---|---|---|
| C1.1 (spec:423) | `E1`: edges `{(c,c),(c,z),(z,c)}`, `T = {z}` | `(0,N) ∉ 𝒯` ∀N; `(1,1) ∈ 𝒯`; `β_0 = ⊤`, `β_a = 0` for `a ≥ 1`; `¬S_1`, `S_2`; `N_S = 2`, `N_T = ⊤` | exact |
| C1.2 (spec:424) | `Fin 4`, edges `{(0,0),(1,2),(2,0),(3,1)}`, `T = {0,1}` | `R = {0,1,2}`, `R_2 = {0,2}`, `X_1 = {0,2,3}`, `X_2 = {0,1,2}`, `𝒯 = ↑(0,2)`, `β_a = 2 − a`, `N_S = N_T = 2` | exact |
| C1.3 (spec:425) | `Fin 2`, edges `{(0,1),(1,0)}`, `T = {0}` | `𝒯 = ∅`, `N_S = N_T = ⊤` | exact |
| C1.4 (spec:426) | `Fin 4`, edges `{(0,1),(1,2),(2,3)}`, `T = {3}` | `𝒯 = ↑(0,4)`, `β_a = 4 − a`, `N_S = N_T = 4` | exact |
| C2.1 (spec:427) | `E1`, `N = 2` | `Rep_1(2)`, `¬Rep_2(2)`, `W_2(c,(c,z)) = ∅` | exact |
| C3.1 (spec:428) | `GapExample.problem` | `WTC({0})`, `¬CL({0})` | exact |
| C3.2 (spec:429) | `Example1.problem` | the four values of `f`, and `X_1 = [−1/2, 1/2]` for `P[[0,1]]` | exact |
| C4.1 (spec:430) | `ER`: `x` with successors `{y₁, y₂}` (`ℓ = 0`); `y₁ → y₁` (0), `y₂ → s` (1), `s → s` (0); `X_f = {y₁,y₂,s}`; `V_f(y₁) = 5`, else 0 | `V^r_0 = (⊤,5,0,0)`, `V^r_1 = V^r_2 = (5,5,1,0)`, `Σ_1`, `RS_1`, `y₂ ∈ R^r ∧ ¬(V^r_1(y₂) ≤ V^r_0(y₂))`, `¬P_1` | exact (`V_f(x) = 0` is irrelevant, note 27) |
| C4.2 (spec:431) | `ER2`: only `x` has an input, with successors `{y₁, y₂}`; `X_f = {y₂}`; `ℓ ≡ 0`, `V_f ≡ 0` | `Σ_1`, `¬P_1` | exact |
| C5.1 (spec:432) | `Counter.system 1, 2, 3` | `N^r_S = 2, 4, 8` | exact |
| C5.2 (spec:433) | `Wielandt.system 2 … 5` | `N^r_S = 2, 5, 10, 17` | exact |
| C5.3 (spec:434) | `C53.system`: `0 → 1 → 0`, `X_f = {0}` | nominal; `¬RSF_N` for every `N ≥ 1` | exact |
| C6.1 (spec:435) | `Rot.system (1/100) (1/2) _ c`, for every `c : Rot.Cost` | `T_c = 25`, `1 ∈ D_ε`, `1/2 ∉ D_ε`, `SH(1,1)`, `¬SH(1,1/2)` | exact |

`decide` occurs only on concrete `Finset` computations (C1.1–C1.4, C2.1, C5.3), which §10 permits.

## 4. Item 2: the M9 work

### 4.1 Fixes for M8-1 to M8-3

| Finding | What was done (file:line) | Verdict |
|---|---|---|
| M8-1 | The 35 declarations are in `auditSupport` (scripts/Audit.lean:228–241). The wildcard row lists its six names (THEOREM_MAP.md:485). VALIDATION.md:116–122 is reworded. A second check enforces the rule. My independent resolver over THEOREM_MAP finds no cited declaration outside the audit lists except the constructors `Rot.Cost.zero` and `.sq` of the audited `Rot.Cost`. | **done** |
| M8-2 | The C5.1–C5.3 rows are back in the M7 table (THEOREM_MAP.md:169–171). The M8 table ends with C6.1 (:189). | **done** |
| M8-3 | README.md no longer has the endpoint summary table, so the stale sentence is gone. The record at THEOREM_MAP.md:640 describes a different change (M9-6). | **done** (record inaccurate) |

### 4.2 The coverage check of `scripts/Audit.lean`

**What it does** (scripts/Audit.lean:260–322).
- It reads `docs/THEOREM_MAP.md` relative to the working directory, so it must run from the project root, as README.md says.
- It keeps every identifier-like token between backticks, without a leading `MPC.` or `.`.
- It resolves each token to every library declaration whose name ends with the token's components. Constructors, recursors, projections, instances and internal declarations are left out.
- It fails if a resolved declaration is not in `auditEndpoints ++ auditSupport`, or if a name occurs twice in those lists.

**Live result.** `map check passed: 747 backticked identifiers in THEOREM_MAP name 435 library declarations (720 in the library), all of them audited; no declaration is listed twice`.

**Negative tests on the scratch copy.** After each test the copy was restored, and a final byte comparison confirmed it.

| Test | Change | Result | Correct? |
|---|---|---|---|
| A | THEOREM_MAP names an unaudited declaration: `` `MPC.Rot.nil` `` | `map check FAILED: 1 declarations named in THEOREM_MAP are not audited`; exit 1 | yes |
| B | THEOREM_MAP names a non-existent declaration: `` `MPC.Rot.sh_nat_typo` `` | passes; exit 0 | gap (M9-4) |
| C | an unaudited name inside a longer span: `` `Rot.nil hε` `` | passes; exit 0 | gap (M9-4) |
| D | `` `MPC.Rot.nil` `` after a span that crosses a line break | passes; exit 0 | gap (M9-4) |
| E | `MPC.Rot.sh_nat` listed twice in a copy of Audit.lean | `map check FAILED: the audit lists contain duplicates (443 entries, 442 distinct)`; exit 1 | yes |
| F | `MPC.DualRail.succSets` removed from a copy of Audit.lean | `map check FAILED: 1 declarations named in THEOREM_MAP are not audited`; exit 1 (as VALIDATION.md:587–589) | yes |
| G | an endpoint `MPC.bogusReviewerTest : (1 : Nat) = 2 := sorry` added to a copy of Audit.lean | `axiom audit FAILED`; exit 1 (as VALIDATION.md:585–586) | yes |

**Today's THEOREM_MAP.**
- No `MPC.`-qualified token is unresolved.
- THEOREM_MAP.md:329–330 is the only code span that crosses a line break. The two tokens it hides on line 330 are `EReal` and `J`, and every declaration they could name is audited.
- 32 library names occur only inside longer spans. Every library declaration with one of those names is audited.

So the gaps of M9-4 hide nothing today.

### 4.3 `scripts/check_items.py`

- **Live result.** `item check passed: all 81 item labels of the spec have a row in the endpoint tables of THEOREM_MAP`.
- **Comparison with the spec.** The 81 labels are:
  - D0.2 (two);
  - Lemma 0(a)–(c);
  - Lemma 1.1(1)–(5);
  - 1.1(i)–(iii), 1.2, 1.3, 1.4(i)–(iv), 1.5(i)–(iv);
  - 2.1–2.6 and the 2.3 remark;
  - 3.1–3.5, 3.6(a)–(c) and the D3 remark;
  - the D4 bound, 4.0–4.3, 4.4(i)–(iii) and 4.5;
  - 5.1–5.3, 5.4a–c, 5.5(a)–(b), the D5.3 presentations and the 5.4 complexity row;
  - 6.0(a)–(c), 6.1–6.3, 6.4(a)–(c) and 6.5;
  - the 13 controls.

  This is every numbered item and sub-part of the spec's theorems and lemmas. M9-5 lists what is not in the list.
- **Negative tests on the scratch copy.**

| Test | Change | Result | Correct? |
|---|---|---|---|
| H | the only row of 6.4(c) deleted | `item check FAILED; no row for: 6.4(c)`; exit 1 | yes |
| I | the row "4.2, deterministic case: `RS_N ⇔ S_N(P_g)`" deleted (two other 4.2 rows remain) | passes; exit 0 | limitation (M9-5) |
| J | the D0.8 row of the coverage table deleted | passes; exit 0 | outside its scope (M9-5) |

### 4.4 The coverage section of THEOREM_MAP (:531–567)

- **Group 1 (theorem parts and controls)** is correct (§3.1, §4.3).
- **Group 2 (claims inside definitions).** All 12 entries of the table (:544–552) were checked against the sources, with the right declaration on the stated line:
  - D0.2 at Basic/Problem.lean:175, 187;
  - D0.7 at Basic/Properties.lean:82, 113, 223;
  - D0.8 at Basic/Properties.lean:147, 152;
  - D1.2 at Ladder/Rungs.lean:132;
  - D3 at Terminal/Reached.lean:225;
  - D4 at Robust/Policies.lean:106, 86;
  - D5.3 at Robust/DualRail.lean:119.

  `shiftedPlan_castSucc` and `shiftedPlan_last` state the "i.e." form of D0.8, and `strongFeasible_iff` and `adm_iff_walk` state the two claims of D0.7.
- **Group 3 (not Lean targets)** is complete. The spec marks five parts as outside the Lean development (spec:244, 314, 348, 352, 396), and :556–562 lists exactly those five, each with the spec's reason.
- **The explanatory sentences** at :564–567 are correctly classified.
- **Missing.** Four sentences are in no group (M9-3).

## 5. Item 3: independent clean build

**Setup.**
- The whole repository was copied without `.lake` (`tar --exclude=./.lake`) to a new folder in the reviewer's temporary directory, outside the repository.
- `diff -rq` against the repository showed no difference apart from the missing `.lake`.
- The README's steps were then run literally from that folder's root, 2026-12-09, 23:39–23:52 UTC.

| README step | Command | Result |
|---|---|---|
| Building, 1 (README.md:47) | `lake exe cache get` | Exit 0 after 8 min 4 s. Lake cloned Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the eight other dependencies at the revisions of `lake-manifest.json` from GitHub. It built Mathlib's `cache` tool (61 jobs) and decompressed 9 116 Mathlib build files (`Completed successfully in 142803 ms!`). |
| Building, 2 (README.md:48) | `lake build` | Exit 0 after 1 min 53 s: `Build completed successfully (5572 jobs)`. The 21 project targets (`LeanMPCTheorems` and its 20 modules) were compiled with no warning, no error and no `sorry` message. |
| Checking, 1 (README.md:56) | `lake env lean scripts/Audit.lean` | Exit 0. Both checks pass, and the output (444 lines) is byte-identical to the run in the repository. |
| Checking, 2 (README.md:57) | `python scripts/check_items.py` | Exit 0: `item check passed: all 81 item labels …` |
| Forbidden constructs (README.md:72–73; VALIDATION.md:94–96) | the two `grep` commands | both return nothing |

- **Pinned versions.** After the build, `lake-manifest.json` and `lean-toolchain` were byte-identical to the repository's. `lake env lean --version` printed Lean 4.36.0, commit `611c117`. The Mathlib checkout was at `fc4f59e`. The build folder holds 7.2 GB.
- **Cross-check.** The reviewer's statement file `ReviewM9.lean` gives byte-identical output in the clean copy and in the repository.

**Steps of the README that did not work as written: none.** Three remarks for an outside reader:
- **Shared cache.** On this machine Mathlib's per-user cache already held the 9 116 files (`No files to download`). So the download itself was not exercised; only the decompression was. A first-time user also downloads them, which needs network access to Mathlib's cache server.
- **Requirements.** The README lists elan (README.md:38). It does not list git, network access to GitHub, or Python 3 (for `check_items.py`; M9-2).
- **Path length.** The deepest file under `.lake` has a relative path of 153 characters. On Windows without long-path support (the case here: `LongPathsEnabled = 0`), the project folder's absolute path must therefore stay below about 100 characters. The README does not say so. The reviewer's folder satisfied this.

## 6. Item 4: README.md for an outside reader

| README | Claim | Verdict |
|---|---|---|
| :3–6 | "A complete … formalization of six theorems … Every statement is proved, with no `sorry`, and the proofs use only Lean's three standard axioms." | The axiom and `sorry` claims are true (§8). "Complete" and "every statement" overstate: parts of Theorem 5 and three remarks are outside the Lean development (M9-2). |
| :10–12 | arbitrary types, no topology, compactness or sign assumptions; values in `EReal`, onsets and profiles in `ℕ∞` | true for the setting. Individual theorems carry the spec's sign hypotheses (2.2, 4.4(ii)). |
| :14–18 (Theorem 1) | rungs form an up-set; every up-set arises from a finite digraph problem; no further implication; profiles, onsets, a two-state example | true (1.1–1.5) |
| :19–21 (Theorem 2) | `Λ(a,b)` iff `Rep_b(N)`; "this gives descent, summability and existence of b-warm ε-sequences" | true, but the hypotheses of 2.2 and 2.3 are omitted (M9-2) |
| :22–24 (Theorem 3) | the terminal set can be cut down to reached states; largest WTC and control-invariant sets; gap example; Example 1 | true (3.1–3.6) |
| :25–26 (Theorem 4) | robust Bellman, `RS_N ⇔ Σ_N`, closed-loop guarantees | true (4.0–4.5) |
| :27–29 (Theorem 5) | `2^n` bound, counters attaining `2^{n/2}`, dual-rail simulation, nominal systems, Wielandt onset `(n−1)² + 1` | true. The complexity results are rightly not claimed here, but :3–6 claims them implicitly (M9-2). |
| :30–32 (Theorem 6) | exact condition for the sampled shift property; "shifting by one sampling period fails and shifting by integer periods succeeds" | first half true. The paradox sentence is ambiguous and omits `T < T_c` (M9-2). |
| :34, :80 | THEOREM_MAP gives name, file and line of each statement, and the coverage | true |
| :36–40 | Lean 4.36.0, Mathlib `v4.36.0`, options | true (§5) |
| :44–51 | building commands; VALIDATION records a clean build | true (§5) |
| :60–65 | 116 endpoints and 326 supporting declarations, "the definitions and every declaration that THEOREM_MAP cites" | counts true. "The definitions" should read "all definitions of D0–D6" (M9-2). |
| :66–68 | coverage check | describes the check accurately. Its limits are M9-4. |
| :69–71 | item check over 81 labels, "theorem parts, the claims of D0.2, D3, D4, D5.3, and the 13 controls" | true |
| :72–73 | no forbidden constructs | true (§8) |
| :75–110 | documents and layout | true. It matches spec §2 (spec:54–87), plus `check_items.py` and `CLAUDE.md`. |
| :114–122 | reading the Lean statements; two early statements false when `X` is nonempty and `U` empty | true (spec amendments A-1, A-2; the counterexamples are audited) |
| :123–124 | "Three endpoints are slightly stronger … note 46" | four declarations in three groups today, five in four with M9-1 (M9-1) |

## 7. Item 5: the acceptance criteria of §12

| § | Criterion | Evidence | Status |
|---|---|---|---|
| 12.1 | `lake build` succeeds from a clean checkout with the pinned toolchain and Mathlib | §5: fresh copy without `.lake`; `lake exe cache get` and `lake build` exit 0; 5572 jobs; Lean 4.36.0 (`611c117`), Mathlib `fc4f59e`; manifest unchanged. VALIDATION.md:30–59 records the Prover's own clean build. | **met** |
| 12.2 | no `sorry`, `admit`, `axiom` declarations, `native_decide`, `implemented_by`, `unsafe` | §8: the two VALIDATION searches and two wider searches return nothing in the sources (the only hits are the doc comment and message strings of `scripts/Audit.lean`). All 1 307 library constants depend on no `sorryAx` and no other axiom. | **met** |
| 12.3 | `Audit.lean` imports the library and collects the axioms of every §11 declaration, failing on others | §4.2, §8: all 100 §11 names, the 13 controls and 326 supporting declarations are audited. Only the three permitted axioms occur. The check fails on `sorry` (test G). | **met** |
| 12.4 | every endpoint states its item exactly, or is stronger with the step named and labelled; equivalence lemmas for representation changes; THEOREM_MAP records declaration, file, line and lemmas | §3.1: 111 exact, 5 stronger with a one-step derivation. §3.3: equivalence lemmas. §9: every file/line correct. But one stronger endpoint lacks its label (M9-1). | **met for the statements; open on one label (M9-1)** |
| 12.5 | every control of §10 is proved | §3.4: 13 of 13, exact | **met** |
| 12.6 | VALIDATION records the Lean version, Mathlib revision, date, commands, audit output and number audited | VALIDATION.md:8–26 (environment, commands); :114–133 (442 declarations, axiom breakdown); :137–582 (output byte-identical to the live run); :584–591 (negative checks) | **met** |
| 12.7 | every milestone has an independent review; every finding resolved or recorded as an accepted decision | `docs/REVIEW_M1_M2.md` … `REVIEW_M8.md`, and this file for M9. THEOREM_MAP.md:569–640 records the resolution of R-1–R-6, M3-1–M3-5, M4-1–M4-2, M5-1–M5-3, M6-1–M6-2, M7-1–M7-3 and M8-1–M8-3. M9-1 to M9-6 are still to be resolved or accepted. | **met for M1–M8; open for M9** |

## 8. Axioms, gaps and regression

- **Project audit.** In the repository and in the clean copy, `lake env lean scripts/Audit.lean` exits 0 and ends with:
  - `axiom audit passed: 116 endpoints and 326 supporting declarations use only propext, Classical.choice, Quot.sound`;
  - `map check passed: …` (§4.2).

  The 442 audited declarations are 416 with all three axioms, 7 with `[propext, Quot.sound]`, 2 with `[propext]` and 17 with none. This is the breakdown of VALIDATION.md:124–133, and the 444 output lines equal VALIDATION.md:138–581 byte for byte.
- **Every constant of the library** (ReviewM9d.lean). A read-only `run_cmd` ran `collectAxioms` on all 1 307 constants of the `LeanMPCTheorems` modules, including auxiliary and compiler-generated ones. The union of their axioms is `{propext, Classical.choice, Quot.sound}`: 888 use all three, 205 `[propext, Quot.sound]`, 75 `[propext]` and 139 none.
- **Gaps.** These searches ran over the sources:

  ```
  grep -rnwE "sorry|admit|native_decide|implemented_by|unsafe|axiom" LeanMPCTheorems LeanMPCTheorems.lean scripts
  grep -rniE "sorry|admit|native|implemented_by|unsafe|axiom" LeanMPCTheorems LeanMPCTheorems.lean
  grep -rnE "\bopaque\b|@\[extern|\bextern\b|set_option|\bmacro\b|\belab\b|\bsyntax\b|debug\.|skipKernel|ofReduceBool|trustCompiler|partial def|@\[csimp|run_tac" LeanMPCTheorems LeanMPCTheorems.lean scripts
  ```

  The first matches only `scripts/Audit.lean:7, 256, 257` (a doc comment and message strings). The others find nothing.
- **Decidability.** Instances occur only on concrete systems (Controls.lean:264, 314, 371; Ladder/Onsets.lean:354–369 for `E1`). The binders `[DecidableEq V] [DecidableRel E]` occur only in the auxiliary `Finset` section of Ladder/Onsets.lean (:229), and `[DecidableEq X]` only where the D5.1 code block prescribes it.
- **Regression.** The seven earlier scratch files were run again: `ReviewAxioms` (M1–M2), `ReviewM3` to `ReviewM8`. All outputs are byte-identical to the original runs. So none of the M1–M8 statements, axiom sets and printed definitions checked in earlier reviews has changed.

## 9. File/line entries of THEOREM_MAP

- **Tables.** A script compared every file/line entry of the endpoint, definition and auxiliary-lemma tables with the declaration lines in the sources: 418 entries, including line numbers in parentheses and the six names of the expanded `*_snoc` row (:485).
  - All are correct.
  - The 13 names the script flags are notation in text columns, as in earlier reviews: `U`, `N`, `s`, `R_b` (68), `P_g` (91), `z` (118), `IsNominal` (165, 171), `Y_N`, `Pre_R` (241), and `v_d`, `w`, `r` (257).
- **Coverage table.** The 12 entries of :544–552 are correct (§4.4).
- **Prose references** of notes 1–50 are correct; the sources and these lines are unchanged since the M8 review.
- **Table integrity.** No row of THEOREM_MAP.md, VALIDATION.md, README.md or CLAUDE.md has an unescaped `|` inside a cell.
- **CLAUDE.md:64 and THEOREM_MAP.md:21** give M9 as "done (awaiting review)".

## 10. Requested actions

The task instructions said not to edit existing files, so the actions below are left to the owners named.

| Owner | Action | Finding |
|---|---|---|
| Prover | Label `gamma_attained_of_finite` "stronger" with its step (THEOREM_MAP.md:75), add it to note 46, and correct the count at README.md:123. | M9-1 |
| Prover | README.md:3–6: claim that every Lean target is proved, and name the parts the spec keeps outside the Lean development. Reword :30–32 (sampling paradox), :19–21 (hypotheses), :62 ("all definitions of D0–D6"), and list Python 3 under Toolchain. | M9-2 |
| Prover | Add the four sentences of M9-3 (spec:155, 168, 397, 437) to the coverage section. | M9-3 |
| Prover (or Leader: accept) | Make the coverage check parse code spans across line breaks, scan names inside longer spans, and fail on unresolved `MPC.` tokens. Or record the limits as accepted. | M9-4 |
| Prover (optional) | Extend `check_items.py` to the coverage table, or state its scope wherever it is cited. | M9-5 |
| Prover | Reword the M8-3 resolution (THEOREM_MAP.md:640). | M9-6 |
| Prover | Link this file from the reviewer record (THEOREM_MAP.md:642, "M9: final check; see VALIDATION.md"), record how each M9 finding was resolved or accepted, and update the M9 status at THEOREM_MAP.md:21, VALIDATION.md:11 and CLAUDE.md:64. | §12.7 |
| Leader | Decide whether M9-4 and M9-5 are fixed or accepted, then merge M9. | M9-4, M9-5 |

## 11. Final verdict

**The project meets the specification in substance.**
- All Lean targets of revision 6 are proved: 100 §11 declarations, 3 remark declarations and 13 controls, 116 endpoints in all.
- 111 endpoints state their items exactly. 5 are strictly stronger, and each gives its item in one step, as §12.4 allows.
- The definitions match D0–D6. Every representation change has a proved equivalence lemma, and the controls exclude vacuous definitions.
- The library builds from a clean checkout with the pinned toolchain and Mathlib.
- It contains no `sorry`, no axiom declaration and no forbidden construct. Every one of its 1 307 constants uses only `propext`, `Classical.choice` and `Quot.sound`.

**Acceptance (§12) is complete except for documentation.**
- Criterion 4 needs the "stronger" label of `gamma_attained_of_finite` (M9-1).
- Criterion 7 needs the resolution or acceptance of M9-1 to M9-6 in THEOREM_MAP.

None of these requires a change to a Lean statement, definition or proof. Once the Prover has made the documentation fixes of §10 and the Leader has accepted or fixed M9-4 and M9-5, the project meets the specification in full.
