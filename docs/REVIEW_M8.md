# Review of milestone M8

Reviewer report (spec §13, role *Reviewer*), 2026-12-10.

**Scope.** This review covers:
- the 12 M8 entries of `docs/THEOREM_MAP.md`: Lemma 6.0(a)–(c), Theorems 6.1–6.5 and control C6.1;
- the definitions they rest on: D6.1–D6.4, including the rotation example ROT;
- representation notes 47–50 and their equivalence lemmas;
- the fixes for M7-1 to M7-3 of `docs/REVIEW_M7.md`, including note 46 and the one-step derivation that each stronger endpoint names (spec §12.4, revision 6);
- whether every Lean target of the spec now has an endpoint;
- gaps, axioms, build, THEOREM_MAP file/line entries, agreement of Audit.lean, THEOREM_MAP and VALIDATION, and a re-run of the earlier scratch files.

**Reference.** `MPC_Six_Theorems_Lean_Spec.md`, "Version 2026-12-09, revision 6" (spec:3): 526 lines, 38 491 bytes, modified 2026-12-09 20:06:08. "spec:N" means line N of that file. Lean file paths are relative to `LeanMPCTheorems/`.
- **Changes since the M7 review** (changelog, spec:8):
  - the ODE description of the ROT flow is a remark (spec:396);
  - C6.1 is stated for both costs (spec:435);
  - §12.4 accepts strictly stronger endpoints (spec:493).
- **Where things are.** Theorem 6 is at spec:356–413, C6.1 at spec:435, the M8 names of §11 at spec:480–482, and M8 at spec:525.

**Environment.** Lean 4.36.0 (commit `611c117`). Mathlib at tag `v4.36.0` (commit `fc4f59e`), as pinned in `lake-manifest.json`.

**Constraints.** The reviewer changed no existing file. Every Lean check ran from scratch files outside the repository:
- `ReviewM8.lean`: `#print axioms`, `#check` and `#print`;
- `ReviewM8b.lean`: `#check` of the three one-step derivations of note 46 (§6.1), and one `#synth`;
- `ReviewM8c.lean`: a read-only `run_cmd` that lists the library's declarations, used for the citation check of M8-1;
- `ReviewM8d.lean` and `ReviewM8e.lean`: `#print axioms` of the declarations behind M8-1.

---

## 1. Verdict

| Check | Result |
|---|---|
| M8 statements | **All 12 entries state their items of spec revision 6 exactly** (§3). Every point listed in the task holds (§3.3). |
| Definitions | `CTSystem` has exactly the 18 fields of D6.1, with the spec's names, order and types. `A_T`, `J_T`, `V_T`, `R_t`, `SH` and `Λ_δ` are the texts of D6.2–D6.3. ROT matches D6.4, and its system fields are proved, not assumed (§4). |
| Representation notes 47–50 | None is a representation change that needs an equivalence lemma. `Rot.mem_D_iff` characterises `D_ε`, which is itself defined literally (§5). |
| Fixes M7-1 to M7-3 | All three were applied. The three one-step derivations that note 46 names elaborate in Lean (§6). The M7-2 fix left one cited name outside the audit (part of M8-1). |
| Lean targets | Every Lean target of the spec has an endpoint, and all 13 controls are proved. Only M9 remains (§7). |
| Endpoint list and counts | Audit.lean, the THEOREM_MAP endpoint tables and VALIDATION.md agree: 116 endpoints and 289 supporting declarations, 405 in all. The 116 are the 100 §11 names, the 13 controls and the 3 remark declarations (§7.1). |
| Cited declarations | 35 declarations that THEOREM_MAP cites by name are not audited: one since the M7-2 fix, 34 since M1–M2 (M8-1). All 35 are clean. |
| M1–M7 unchanged | All six earlier scratch files were run again. Their outputs are byte-identical to the earlier runs (§9). |
| No gaps (spec §12.2) | None found (§8). |
| Axioms (spec §12.3) | `#print axioms` ran on all 66 declarations added since the M7 review: 65 use `[propext, Classical.choice, Quot.sound]`, and `Rot.Cost` uses none. The audit passes, and its output matches VALIDATION.md line for line (§9). |
| Build (spec §12.1) | `lake build` succeeds (5572 jobs). All 21 source files re-elaborate with no message (§10). |
| THEOREM_MAP file/line entries | All correct (§11). Three M7 control rows sit in the M8 table (M8-2). |

**M8 passes review.** None of the three findings affects a statement or a proof:
- one minor audit-coverage finding, mostly older than M8;
- two documentation nits.

## 2. Findings

| # | Severity | Summary |
|---|---|---|
| M8-1 | Minor (audit coverage, like R-3 and M3-1) | 35 declarations that THEOREM_MAP cites by name are not in `scripts/Audit.lean`, although VALIDATION.md:81–83 says they are audited. |
| M8-2 | Nit (documentation) | The rows of controls C5.1–C5.3, which belong to M7, sit at the end of the M8 table. |
| M8-3 | Nit (documentation) | README's Controls row still says "the rest follow with their milestones". |

### M8-1. 35 cited declarations are not in the audit list

The principle agreed under R-3 and M3-1 is that every declaration THEOREM_MAP cites by name is audited. The earlier reviews checked only each milestone's new declarations. This review resolved every backticked name in THEOREM_MAP against the full list of library declarations (421 distinct declarations are cited). It found two groups.

- **New case (from the M7-2 fix).** `DualRail.succSets` (Robust/DualRail.lean:65) is now named in the D5.3 definitions row (THEOREM_MAP.md:244) and in the M7-2 resolution (:591). It is not in `auditSupport`. REVIEW_M7 asked only for the name to be added to the row. It should also have asked for the audit entry.
- **Older cases (M1–M2).** The M1–M2 rows of the auxiliary-lemma table and note 36 cite 34 declarations that have never been in Audit.lean. The earlier reviews, including this reviewer's, missed them.

| Declarations | Location | Cited at |
|---|---|---|
| `Problem.finalState_append`, `pre_append_iff`, `prefixCost_append` | Basic/Lemma0.lean:88, 94, 112 | THEOREM_MAP.md:484 |
| `Problem.prefixState_snoc`, `finalState_snoc`, `pre_snoc_iff`, `adm_snoc_iff`, `prefixCost_snoc`, `cost_snoc` | Basic/Lemma0.lean:150–192 | :485 (as `MPC.Problem.*_snoc`) |
| `Problem.coe_add_value` | Basic/Lemma0.lean:202 | :486 |
| `ereal_le_of_forall_pos_le_add`, `ereal_coe_add_le_coe_add_iff`, `exists_lt_of_biInf_lt`, `biInf_le_coe_iff` | Ladder/Rungs.lean:32, 42, 51, 58 | :487 |
| `Problem.reach_antitone`, `finalState_mem_reach` | Ladder/Rungs.lean:205, 210 | :488 |
| `Problem.value_zero_of_mem`, `value_zero_of_notMem`, `cost_nonneg`, `pre_succ_iff`, `prefixCost_succ` | Ladder/Rungs.lean:233, 236, 245, 253, 258 | :489 |
| `rung_mono_right`, `rung_shift_iter`, `rung_one_iff_shiftProp`, `rung_zero_iff_wtc'` | Ladder/Rungs.lean:281, 285, 308, 345 | :490 |
| `warmPlan`, `Problem.warmValue_le_iff` | Committed.lean:46, 190 | :492 |
| `exists_warm_step`, `Problem.warmSeqOf` | Committed.lean:290, 202 | :493 |
| `Problem.mem_admSet_withTerminal`, `value_withTerminal_anti`, `admSet_withTerminal_inter`, `gamma_inter_reach` | Terminal/Reached.lean:110, 126, 137, 152 | :494 |
| `Problem.reach_withTerminal` | Terminal/Reached.lean:103 | :393 (note 36) |
| `DualRail.succSets` | Robust/DualRail.lean:65 | :244, :591 |

- **Where the documents disagree.** VALIDATION.md:81–83 says that the 289 supporting declarations include "all definitions of D0–D6" and "the auxiliary and sanity lemmas". `DualRail.succSets` is a definition of D5.3, and the other 34 are auxiliary lemmas.
- **Reviewer check.** `#print axioms` on all 35 (ReviewM8d.lean, ReviewM8e.lean): 34 use `[propext, Classical.choice, Quot.sound]`, and `warmPlan` uses `[propext, Quot.sound]`.
  - So the finding is bookkeeping only. `collectAxioms` also follows every dependency, so the audited endpoints that use these declarations were already covered.
- **Not affected.**
  - 16 of the 66 new M8 declarations are not in the audit list (§7.1). THEOREM_MAP cites none of them; "right" at THEOREM_MAP.md:301 is an English word, not `Rot.right`.
  - The constructors `Rot.Cost.zero` and `Rot.Cost.sq`, which note 49 names, belong to the audited inductive `Rot.Cost`.
- **Recommendation (Prover).** Add the 35 declarations to `auditSupport`, re-run the audit and update VALIDATION.md. The expected result:
  - 116 endpoints, 324 supporting declarations, 440 in all;
  - 414 declarations with `[propext, Classical.choice, Quot.sound]`, 7 with `[propext, Quot.sound]` (the six of today plus `warmPlan`), 2 with `[propext]` and 17 with none.

  The alternative is to narrow the wording at VALIDATION.md:81–83 and record that the M1–M2 auxiliary rows are not audited. The Leader decides whether this is done before M8 is merged or in M9, the final audit check.

### M8-2. The C5.1–C5.3 rows sit in the M8 table

- THEOREM_MAP.md:187–189 (Control C5.1, C5.2, C5.3) are the last three rows of the M8 table (:173–189), after Control C6.1 (:186).
- Spec §13 assigns C5.1–C5.3 to M7 (spec:524). VALIDATION.md:525–527 also lists them under M7. The M7 table (THEOREM_MAP.md:149–169) now has no control row. At the M7 review the rows were in the M7 table: REVIEW_M7.md §11 cites the C5.3 row at line 171.
- **Recommendation (Prover).** Move the three rows back to the M7 table.

### M8-3. README's Controls row is out of date

- README.md:74 lists all 13 controls, and its status cell reads "proved; the rest follow with their milestones". No control remains. The list is also out of numeric order: `C4_1` and `C4_2` come last.
- **Recommendation (Prover).** Write "proved" and sort the list.

## 3. M8 entries: Lean statement against spec revision 6

The types below are the elaborated types from `#check @name` (ReviewM8.lean). `P : CTSystem X Sig` with `X : Type u_1` and `Sig : Type u_2` arbitrary, and durations are `ℝ≥0` (convention C7).

### 3.1 Lemma 6.0 and Theorems 6.1–6.3, 6.5

| Item (spec) | Declaration | Elaborated type | Verdict |
|---|---|---|---|
| 6.0(a) (403) | `CT.value_add` (Sampled/System.lean:130) | `∀ P (s t : ℝ≥0) (x : X), P.value (s + t) x = ⨅ u, ⨅ (_ : P.dur u = s ∧ P.adm x u), ↑(P.c x u) + P.value t (P.φ x u)` | exact: no hypothesis, as in the spec; the infimum is taken in `EReal` |
| 6.0(b) (404) | `CT.reach_add_subset` (System.lean:151) | `∀ P (s t : ℝ≥0), P.reach (s + t) ⊆ P.reach t` | exact |
| 6.0(c), first part (405) | `CT.diag_shift` (System.lean:162) | `∀ P {δ α β γ : ℝ≥0}, γ ≤ β → P.Diag δ α β → P.Diag δ (α + γ) (β − γ)` | exact: `0 ≤ γ` holds in `ℝ≥0`, and `β − γ` is the real difference because `γ ≤ β` |
| 6.0(c), second part (405) | `CT.diag_mono` (System.lean:171) | `∀ P {δ α β β' : ℝ≥0}, β ≤ β' → P.Diag δ α β → P.Diag δ α β'` | exact |
| 6.1 (406) | `CT.sh_iff` (Sampled/Shift.lean:26) | `∀ P (T δ : ℝ≥0), 0 < δ → δ ≤ T → (P.SH T δ ↔ ∀ y ∈ P.reach δ, P.value T y ≤ P.value (T − δ) y) ∧ (P.SH T δ ↔ P.Diag δ (T − δ) δ)` | exact: both forms, as a conjunction |
| 6.2 (407) | `CT.sh_mono` (Shift.lean:57) | `∀ P (T T' δ : ℝ≥0), 0 < δ → δ ≤ T → T ≤ T' → P.SH T δ → P.SH T' δ` | exact |
| 6.3 (408) | `CT.sh_mul` (Shift.lean:66) | `∀ P (T δ : ℝ≥0) (k : ℕ), 0 < δ → δ ≤ T → 1 ≤ k → P.SH T δ → P.SH (T + (↑k − 1) * δ) (↑k * δ)` | exact (note 48) |
| 6.5 (413) | `CT.sh_of_terminal` (Shift.lean:99) | `∀ P (T δ : ℝ≥0), 0 < δ → δ ≤ T → (∀ y ∈ P.reach T, P.value δ y ≤ P.value 0 y) → P.SH T δ` | exact |

### 3.2 Theorem 6.4 and control C6.1

The three 6.4 theorems share the prefix `∀ (ε a : ℝ) (hε : 0 < ε), ε < 1 → 0 < a → a < 1 → …`.

| Item (spec) | Declaration | Elaborated type after the prefix | Verdict |
|---|---|---|---|
| 6.4(a) (410) | `Rot.sh_nat` (Sampled/Rotation.lean:393) | `∀ (c : Cost) (m : ℕ), 1 ≤ m → ∀ (T : ℝ≥0), ↑m ≤ T → (system ε a hε c).SH T ↑m` | exact, for either cost |
| 6.4(b) (411) | `Rot.not_sh` (Rotation.lean:411) | `∀ c, (∀ (T δ : ℝ≥0), 0 < δ → δ ≤ T → ↑T < Tc ε a → ↑δ ∉ D ε → ¬(system ε a hε c).SH T δ) ∧ ∀ (T : ℝ≥0), 1/2 ≤ T → ↑T < Tc ε a → ¬(system ε a hε c).SH T (1/2)` | exact, for either cost; the second conjunct is the "in particular", with `T ∈ [1/2, T_c)` |
| 6.4(c) (412) | `Rot.sh_iff` (Rotation.lean:497) | `∀ (T δ : ℝ≥0), 0 < δ → δ ≤ T → ((system ε a hε Cost.zero).SH T δ ↔ ↑δ ∈ D ε ∨ Tc ε a ≤ ↑T)` | exact: cost (i) is `Cost.zero` |
| C6.1 (435) | `Controls.C6_1` (Controls.lean:503) | `∀ (c : Rot.Cost), Tc (1/100) (1/2) = 25 ∧ 1 ∈ D (1/100) ∧ 1/2 ∉ D (1/100) ∧ (system (1/100) (1/2) _ c).SH 1 1 ∧ ¬(system (1/100) (1/2) _ c).SH 1 (1/2)` | exact: all five facts of the row, for each cost |

**Reviewer arithmetic for C6.1.**
- `T_c = (1 − 1/2)/(2 · 1/100) = 25`.
- `1 ∈ [1/1.01, 1/0.99]`, the interval for `m = 1`.
- For every `m ≥ 1`, `m/1.01 ≥ 0.990 > 1/2`, so `1/2 ∉ D_ε`.
- `SH(1,1)` is 6.4(a) with `m = T = 1`, and `¬SH(1,1/2)` is 6.4(b) with `T = 1 < 25`.

So the control agrees with the theorems. For each cost it exhibits one instance of `SH` that holds and one that fails, which guards the definition against vacuity.

### 3.3 The points listed in the task

- **The `CTSystem` structure.** `#print MPC.CTSystem` shows exactly the 18 fields of D6.1 (spec:361–381), with the spec's names, order and types: `dur`, `nil`, `app`, `dur_nil`, `dur_app`, `eq_nil`, `split`, `φ`, `φ_nil`, `φ_app`, `adm`, `adm_nil`, `adm_app`, `c`, `c_nil`, `c_app`, `Vf`, `Xf`.
  - `split` is `∀ w (s t : ℝ≥0), dur w = s + t → ∃! p : Sig × Sig, dur p.1 = s ∧ dur p.2 = t ∧ app p.1 p.2 = w`, as in the spec.
  - There is no further field and no class argument.
- **A_T, J_T, V_T, R_t, SH and Λ_δ** are the texts of D6.2–D6.3 (§4.1).
- **The condition 0 < δ ≤ T.** 6.2, 6.3 and 6.5 assume `0 < δ` and `δ ≤ T`, as revision 5 states (spec:407, 408, 413), and so does 6.1. 6.2 also assumes `T ≤ T′`.
- **Both forms of 6.1.** `CT.sh_iff` is the conjunction of `SH(T,δ) ⇔ ∀ y ∈ R_δ, V_T(y) ≤ V_{T−δ}(y)` and `SH(T,δ) ⇔ Λ_δ(T−δ, δ)`.
- **The ROT system** matches D6.4 in every component (§4.2):
  - the signal type: measurable, `|u| ≤ ε`, and zero outside `[0,t)`;
  - concatenation;
  - the explicit flow formula;
  - `adm ≡ True`;
  - the closed sector `X_f`;
  - `V_f ≡ 0`;
  - the two costs, `T_c` and `D_ε`.
- **ROT satisfies the `CTSystem` fields by proofs.** `#print MPC.Rot.system` shows every Prop field (`dur_nil`, `dur_app`, `eq_nil`, `split`, `φ_nil`, `φ_app`, `adm_nil`, `adm_app`, `c_nil`, `c_app`) as a proof term.
  - The definition takes `(ε a : ℝ) (hε : 0 < ε) (c : Cost)` and no other hypothesis.
  - `hε` serves only to build the empty signal: `Rot.nil` needs `0 ≤ ε`.
- **The standing assumptions 0 < ε < 1 and 0 < a < 1** (spec:394, "with 0 < ε < 1 and 0 < a < 1"; spec:409, "For ROT(ε, a, ·)") appear in full only on the three 6.4 theorems. `Rot.system` takes only `0 < ε`, which is one of them.
  - The proofs do not use some of them. Those keep `_` names, following the convention of CLAUDE.md: `_hε1`, `_ha` and `_ha1` in `sh_nat` (Rotation.lean:393), and `_ha1` in `not_sh` (:411).
  - `Signal`, `app`, `e`, `flow`, `sector`, `Cost`, `cost`, `Tc` and `D` take none of them. Neither do Lemma 6.0 and Theorems 6.1–6.3 and 6.5. C6.1 uses values that satisfy them.
- **Both costs.**
  - `inductive Rot.Cost | zero | sq` (Rotation.lean:258) has exactly two constructors, and `cost` (:265) maps them to `0` and `∫ τ, s.u τ ^ 2`. These are costs (i) and (ii) of D6.4.
  - 6.4(a), 6.4(b) and C6.1 quantify over `c : Cost`, and 6.4(c) fixes `Cost.zero`.
  - `Rot.Cost` has no derived instance: `#synth DecidableEq MPC.Rot.Cost` fails.

## 4. Definitions

### 4.1 D6.1–D6.3 (checked with `#print`)

| Spec | Lean (Sampled/System.lean) | Verdict |
|---|---|---|
| D6.1 (358–382) | `structure CTSystem (X : Type*) (Sig : Type*)` (27) | match: the 18 fields of the spec's code block (§3.3) |
| `A_T(x)` (385) | `admSet T x := {u \| P.dur u = T ∧ P.adm x u ∧ P.φ x u ∈ P.Xf}` (61) | match |
| `J_T(x,u)` (386) | `J x u := P.c x u + P.Vf (P.φ x u)` (65) | match. The formula does not involve `T`, so `J` takes no `T` (note 47) |
| `V_T(x)` (387) | `value T x := ⨅ u ∈ P.admSet T x, (P.J x u : EReal)` (69) | match (convention C2) |
| `R_t` (388) | `reach t := {y \| ∃ x u, P.dur u = t ∧ P.adm x u ∧ P.φ x u = y}` (73) | match |
| `SH(T,δ)` (391) | `SH T δ := ∀ x u' u'', P.dur u' = δ → P.dur u'' = T − δ → P.app u' u'' ∈ P.admSet T x → ∀ η : ℝ, 0 < η → ∃ v ∈ P.admSet T (P.φ x u'), P.J (P.φ x u') v ≤ P.J x (P.app u' u'') − P.c x u' + η` (79) | match, clause by clause. It is defined for all `T, δ`, and every statement about it assumes `0 < δ ≤ T` |
| `Λ_δ(α,β)` (392) | `Diag δ α β := ∀ y ∈ P.reach β, P.value (α + δ) y ≤ P.value α y` (85) | match; `α, β, δ ≥ 0` because they are in `ℝ≥0` |

### 4.2 D6.4, the rotation example (spec:394–399; Sampled/Rotation.lean)

| D6.4 | Lean | Verdict |
|---|---|---|
| `X = ℂ` | `system ε a hε c : CTSystem ℂ (Signal ε)` (274) | match |
| signals of duration `t`: measurable `u : ℝ → ℝ`, `\|u(τ)\| ≤ ε` for all `τ`, `u(τ) = 0` for `τ ∉ [0,t)` | `structure Signal (ε : ℝ)` (34) with fields `dur : ℝ≥0`, `u : ℝ → ℝ`, `meas : Measurable u`, `bound : ∀ τ, \|u τ\| ≤ ε`, `supp : ∀ τ ∉ Ico 0 ↑dur, u τ = 0` | match. A signal of duration `t` is a `Signal ε` with `dur = t`, as D6.1 requires one signal type with a duration. `Signal.ext'` (45): `dur` and `u` determine a signal |
| `(u ⊕ v)(τ) = u(τ)` for `τ < dur u`, else `v(τ − dur u)` | `app s t` (53): `dur := s.dur + t.dur`, `u τ := if τ < s.dur then s.u τ else t.u (τ − s.dur)` | literal |
| `φ(z,u) = exp(2πi(t + ∫u)) · z` with `t = dur u` | `flow z s := e (s.dur + ∫ τ, s.u τ) * z` (270), `e θ := Complex.exp (2 * π * I * θ)` (192) | literal. The ODE description is a remark (spec:396) and is not formalised |
| `adm ≡ True` | `adm := fun _ _ => True` | match |
| `X_f = {r · exp(2πiθ) : r ≥ 0, 0 ≤ θ ≤ a}` | `sector a := {z \| ∃ r, 0 ≤ r ∧ ∃ θ ∈ Icc 0 a, z = ↑r * e θ}` (239); `Xf := sector a` | match |
| `V_f ≡ 0` | `Vf := fun _ => 0` | match |
| costs (i) `c ≡ 0`, (ii) `c(z,u) = ∫ u²` | `Cost` (258), `cost` (265), `c := fun _ s => cost c s` | match |
| `T_c = (1 − a)/(2ε)` | `Tc ε a := (1 − a) / (2 * ε)` (329) | literal |
| `D_ε = ⋃_{m ≥ 1} [m/(1+ε), m/(1−ε)]` | `D ε := ⋃ (m : ℕ) (_ : 1 ≤ m), Icc (↑m / (1 + ε)) (↑m / (1 − ε))` (333) | literal |

## 5. Representation notes 47–50

| Note | Content | Equivalence lemma | Verdict |
|---|---|---|---|
| 47 (THEOREM_MAP.md:454) | `ℝ≥0` durations with truncated subtraction; `J` without `T`; `SH` defined for all `T, δ`; the infimum of 6.0(a) as `⨅ u, ⨅ (_ : …), …` | None needed. `ℝ≥0` is the spec's own type (C7 and the D6.1 code block). The truncated differences `T − δ` and `β − γ` occur only under `δ ≤ T` and `γ ≤ β`, where they are the real differences (Mathlib's `NNReal.coe_sub`). | accepted |
| 48 (:461) | 6.1 as a conjunction; "every integer `k ≥ 1`" as `k : ℕ` with `1 ≤ k`; `(k−1)δ` as `((k : ℝ≥0) − 1) * δ` | None needed. The two index sets are the same, and `(k : ℝ≥0) − 1 = k − 1` for `k ≥ 1`. | accepted |
| 49 (:464) | ROT: `hε`, `Signal`, `∫` over `ℝ`, `e`, the explicit flow, the costs, `∀ c`, `T_c`, `D_ε` | None needed; every component is literal (§4.2). `Rot.mem_D_iff` (Rotation.lean:382), under `0 < ε < 1`, is `δ ∈ D_ε ⇔ ∃ m ≥ 1, δ(1−ε) ≤ m ≤ δ(1+ε)`. It characterises `D_ε`; it is not a change of representation. | accepted |
| 50 (:475) | C6.1 for an arbitrary `c : Rot.Cost` | none needed | accepted |

**Observations on note 49 (no action).**
- **Measurability.** `Measurable` is Mathlib's measurability for the Borel σ-algebra on `ℝ`, and note 49 says "(Borel)". The spec writes "measurable `u : ℝ → ℝ`". Under the Lebesgue reading the signal class would be larger, but the 6.4 statements would not change. Reviewer's argument, not formalised:
  - In ROT, `φ`, `c`, `A_T` and `J` depend on a signal only through `dur u`, `∫u` and `∫u²`.
  - Every signal that is only Lebesgue measurable has a Borel modification with the same bound, support and integrals.
  - So `SH(T,δ)` has the same truth value under either reading.
- **The integral.** The spec writes `∫u` without bounds, and `∫ τ, s.u τ` is the integral over `ℝ`. Since `u` vanishes outside `[0,t)`, it equals `∫_0^t u`.

## 6. Fixes for M7-1 to M7-3 of `docs/REVIEW_M7.md`

| Finding | Recommendation | What was done (file:line) | Verdict |
|---|---|---|---|
| M7-1 | record that the complexity classification of 5.4 and 5.5(c) are not Lean targets | M7 table row THEOREM_MAP.md:169; note 40 (:412–420): "The complexity classification of 5.4 and Theorem 5.5(c) are not Lean targets" | **done** |
| M7-2 | escape the two pipes; add `DualRail.succSets` to the D5.3 row | `\|R\|` at :167 and `\|T\|` at :518 are escaped, and so is the new `\|∫u\|` at :526. A script finds 0 broken rows in THEOREM_MAP.md and VALIDATION.md. The D5.3 row (:244) lists `.succSets` (65) | **done**. The new name is not audited (M8-1) |
| M7-3 | an accepted decision for the stronger endpoints | Spec revision 6, §12.4 (spec:493), accepts a strictly stronger endpoint when the item follows in one step. The rows at :68, :141 and :165 say "stronger" and name the step. Note 46 (:447–453) collects them, and the resolution is at :592–593 | **done** (§6.1) |
| (§12 of that review) | link the M7 review and update the M7 status | THEOREM_MAP.md:19 and :586–593; CLAUDE.md:62; VALIDATION.md:11 | **done** |

Every finding of the earlier reviews is recorded with its resolution in THEOREM_MAP.md:531–593, as spec §12.7 requires. The M8 entry (:595) reads "awaiting review".

### 6.1 The one-step derivations of note 46

Each step was elaborated by `#check` against the item's statement (ReviewM8b.lean), and all type-check.

| Group | Item (spec) | Endpoint | Step named by THEOREM_MAP | Lean check | Kind of step (§12.4) |
|---|---|---|---|---|---|
| 2.3 remark | "the hypothesis on `V_{a+1}`", i.e. `V_{a+1}(s) > −∞` for every `s ∈ R_b`, "holds whenever ℓ ≥ 0 and V_f ≥ 0, and whenever U is finite" (spec:219) | `value_bot_lt_of_nonneg` (Committed.lean:336), `value_bot_lt_of_finite` (:342): `⊥ < P.value N s` for every `N`, `s` | specialise `N := a + 1` and `s ∈ R_b` (:68, :449–450) | `fun s _ => value_bot_lt_of_nonneg P hℓ hVf (a + 1) s : ∀ s ∈ P.reach b, ⊥ < P.value (a + 1) s`, and the same with `value_bot_lt_of_finite` | specialising variables |
| 3.6(a) | "the sequence (q_N) is strictly increasing", with `q_1 = 1/4` and `N ≥ 1` (spec:244–245) | `Example1.q_strictMono : StrictMono q` on all of `ℕ`, with `q 0 = 0` (Example1.lean:225; note 37) | specialise to `N ≥ 1`: `q_strictMono (Nat.lt_succ_self N)` (:141, :451–452) | `fun N (_ : 1 ≤ N) => q_strictMono (Nat.lt_succ_self N) : ∀ N, 1 ≤ N → q N < q (N + 1)`; also `q_strictMono.strictMonoOn {N \| 1 ≤ N}` | specialising variables |
| 5.4c | "for nominal systems: Pre_R preserves arbitrary unions" (spec:343–345) | `Nominal.preR_sUnion` (Nominal.lean:45), with no `IsNominal` hypothesis | drop the hypothesis `IsNominal` (:165, :453) | `fun _ => preR_sUnion P 𝒴 Y hY : P.IsNominal → … → ↑(P.preR Y) = ⋃ Z ∈ 𝒴, ↑(P.preR Z)` | dropping a hypothesis |

Each step is a single application of the endpoint. That is what spec §12.4 requires.

## 7. Lean targets: only M9 remains

- **Spec §11** (spec:441–485) names 100 declarations outside the Controls row. The list is unchanged since the M7 review. All 100 exist and all are in `auditEndpoints`, including the 11 M8 names `CT.*` and `Rot.*`.
- **Controls.** Spec §10 (spec:419–435) has 13 controls. All are proved (`Controls.C1_1` … `Controls.C6_1`), all are in `auditEndpoints`, and VALIDATION.md:514–528 lists them with their milestones.
- **Remarks with declarations.** The 2.3 remark (`value_bot_lt_of_nonneg`, `value_bot_lt_of_finite`) and the 3.2 remark (`gamma_attained_of_finite`) are endpoints.
- **Items.** A script compared the item labels 2.1–6.5 of the spec with the first column of the THEOREM_MAP endpoint tables, and every item has a row. Lemma 0, Lemma 1.1 and Theorem 1 were checked the same way in the earlier reviews; their rows are unchanged.
- **Parts that are not Lean targets** are all recorded:
  - the ODE remark of D6.4 (spec:396; note 49);
  - the remark of 3.6 (note 36);
  - the remark of D5.1, the complexity classification of 5.4, and 5.5(c) (THEOREM_MAP.md:169; note 40).
- **Modules.** The three Sampled modules of spec §2 (spec:78–80) exist and are imported by `LeanMPCTheorems.lean`.

So every Lean target of the spec has an endpoint, and only M9 remains, together with the bookkeeping of M8-1 to M8-3.

### 7.1 Endpoint list and counts

| Source | Endpoints | Supporting | Total |
|---|---|---|---|
| `scripts/Audit.lean`, live run | 116 | 289 | 405 |
| VALIDATION.md:76–83 and :505 | 116 | 289 | 405 |
| THEOREM_MAP endpoint tables | 116 names, identical to `auditEndpoints` | — | — |

**Comparison with spec §11.** The 116 audited endpoints are:
- the 100 §11 names;
- the 13 controls;
- the three declarations for the remarks of 2.3 and 3.2.

No §11 name is missing.

**Axiom breakdown.** The live run has:
- 380 declarations with `[propext, Classical.choice, Quot.sound]`;
- 6 with `[propext, Quot.sound]`;
- 2 with `[propext]`;
- 17 with none. The new one is `Rot.Cost`.

VALIDATION.md:89–95 gives the same numbers and the same declarations.

**Arithmetic.** Since the M7 review:
- +12 endpoints: the 11 names of Theorem 6 and C6.1;
- +38 supporting declarations: 66 new, minus 12 endpoints, minus 16 not listed.

That gives 355 + 50 = 405.

**New declarations not in the audit list.** 16 of the 66 are not listed: `Rot.Signal.ext'`, `nil`, `const`, `left`, `right`, `app_u_sq`, `integrable_ind`, `integral_ind`, `Signal.norm_le`, `Signal.integrable`, `Signal.integrable_sq`, `integral_const`, `e_zero`, `norm_e`, `J_eq` and `flow_e`.
- THEOREM_MAP cites none of them.
- All 16 are clean (§9).

## 8. No gaps (spec §12.2)

Run from the project root:

```
grep -rnwE "sorry|admit|native_decide|implemented_by|unsafe|axiom" LeanMPCTheorems LeanMPCTheorems.lean scripts
grep -rniE "sorry|admit|native|implemented_by|unsafe|axiom" LeanMPCTheorems LeanMPCTheorems.lean
grep -rnE "\bopaque\b|@\[extern|\bextern\b|set_option|\bmacro\b|\belab\b|\bsyntax\b|debug\.|skipKernel|ofReduceBool|trustCompiler|partial def|@\[csimp|run_tac" LeanMPCTheorems LeanMPCTheorems.lean scripts
```

**Results.**
- The first search matches only the doc comment and the message strings of `scripts/Audit.lean` (lines 7, 240, 241). None of these is a declaration.
- The second and third searches find nothing.
- **Decidability.** The Sampled modules declare no instance and have no `Decidable` binder.
- **`decide` and `classical`.** Neither appears in `Sampled/*.lean` or in the C6.1 part of Controls.lean (lines 495–522).

## 9. Axioms (spec §12.3) and M1–M7 regression

**Project audit.**
- `lake env lean scripts/Audit.lean` exits with code 0. It ends with `axiom audit passed: 116 endpoints and 289 supporting declarations use only propext, Classical.choice, Quot.sound`.
- All 405 `ok` lines and the final line are identical to the output recorded in VALIDATION.md:100–505.

**M1–M7 regression.** The six earlier scratch files (`ReviewAxioms`, `ReviewM3`, `ReviewM4`, `ReviewM5`, `ReviewM6`, `ReviewM7`) were run again. All six outputs are byte-identical to the earlier runs. So none of the M1–M7 statements checked before has changed, and neither have their axioms or the printed definitions.

**Independent `#print axioms`** on the 66 declarations added since the M7 review (ReviewM8.lean):

| File | Declarations | Axioms |
|---|---|---|
| Sampled/System.lean | 18: `CTSystem` and its `admSet`, `J`, `value`, `reach`, `SH`, `Diag`, `value_le_J`, `J_app`, `app_mem_admSet`, `exists_split`, `value_le_value_of`, `value_eq_top`; `CT.value_add`, `CT.reach_add_subset`, `CT.reach_anti`, `CT.diag_shift`, `CT.diag_mono` | all `[propext, Classical.choice, Quot.sound]` |
| Sampled/Shift.lean | 4: `CT.sh_iff`, `CT.sh_mono`, `CT.sh_mul`, `CT.sh_of_terminal` | all `[propext, Classical.choice, Quot.sound]` |
| Sampled/Rotation.lean | 43: `Rot.Signal`, `Signal.ext'`, `app`, `nil`, `const`, `left`, `right`, `app_u`, `app_u_sq`, `integrable_ind`, `integral_ind`, `Signal.norm_le`, `Signal.integrable`, `Signal.integrable_sq`, `Signal.abs_integral_le`, `integral_app`, `integral_sq_app`, `integral_const`, `e`, `e_add`, `e_int`, `e_zero`, `norm_e`, `e_eq_e`, `polar`, `sector`, `mem_sector_of`, `mem_sector_unit`, `Cost`, `cost`, `flow`, `system`, `Tc`, `D`, `J_eq`, `flow_e`, `exists_signal`, `exists_zero_signal`, `reach_univ`, `mem_D_iff`, `sh_nat`, `not_sh`, `sh_iff` | 42 use `[propext, Classical.choice, Quot.sound]`; `Rot.Cost` uses none |
| Controls.lean | 1: `Controls.C6_1` | `[propext, Classical.choice, Quot.sound]` |

No instances were added. All 66 declarations use only permitted axioms. The 35 declarations of M8-1 are clean too (§2).

## 10. Build (spec §12.1)

- `lake build`: `Build completed successfully (5572 jobs)`.
- Fresh elaboration of each source file with `lake env lean <file>` gives exit code 0 and no messages for all 21 files:
  - the 20 modules under `LeanMPCTheorems/`, including the new `Sampled/System.lean`, `Sampled/Shift.lean` and `Sampled/Rotation.lean`;
  - `LeanMPCTheorems.lean`.
- The reviewer did not delete build outputs, so it made no clean rebuild. VALIDATION.md:32–57 records the Prover's clean rebuild, which lists the three Sampled modules.

## 11. File/line entries of THEOREM_MAP

- **Tables.** A script compared every file/line entry with the declaration lines in the sources: 412 entries in the endpoint, definition and auxiliary-lemma tables, including the line numbers in parentheses.
  - All entries are correct.
  - The script flagged 13 names, all of them notation or words in text columns, not declarations: `U`, `N`, `s`, `R_b` (line 68), `P_g` (91), `z` (118), `IsNominal` (165 and 189), `Y_N`, `Pre_R` (241), and `v_d`, `w`, `r` (257). The declarations on those rows matched.
- **M8 rows.** All are correct:
  - the endpoint rows (:175–186);
  - the D6 definitions rows (:247–253);
  - the M8 auxiliary rows (:524–528): System.lean:90–118 and :157; Rotation.lean:123, 174, 179, 169; 195, 202, 217, 230, 242, 246; 351, 367, 375, 382.
- **Controls.lean.** The new import moved every declaration down by one line. Every Controls entry agrees with the new lines: C3_1 31, C4_1 166, C4_2 199, C1_1 223, C1_2 282, C1_3 348, C1_4 388, C2_1 399, C3_2 423, C5_1 445, C5_2 454, C5_3 488 and C6_1 503.
- **Prose references.** The references in notes 1–50 were checked, including the new Rotation.lean:382 (note 49). All are correct.
- **Table integrity.** No row of THEOREM_MAP.md or VALIDATION.md has an unescaped `|` inside a cell.

## 12. Requested actions

The task instructions said not to edit existing files, so the actions below are left to the owners named.

| Owner | Action | Finding |
|---|---|---|
| Prover | Add the 35 declarations of M8-1 to `auditSupport`, re-run the audit and update VALIDATION.md. Expected: 116 + 324 = 440; 414 / 7 / 2 / 17. Alternatively, narrow the wording of VALIDATION.md:81–83. | M8-1 |
| Leader | Decide whether M8-1 is fixed before M8 is merged or in M9. | M8-1 |
| Prover | Move the rows THEOREM_MAP.md:187–189 (C5.1–C5.3) back to the M7 table. | M8-2 |
| Prover | README.md:74: write "proved" and sort the list of controls. | M8-3 |
| Prover | Link this file from THEOREM_MAP's reviewer record (line 595, "M8: awaiting review"), and update the M8 status at THEOREM_MAP.md:20, VALIDATION.md:11 and CLAUDE.md:63. | — |
