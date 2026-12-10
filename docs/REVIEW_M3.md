# Review of milestone M3

Reviewer report (spec §13, role *Reviewer*), 2026-12-09.

**Scope.** This review covers:
- the 14 M3 entries of `docs/THEOREM_MAP.md`: Theorems 4.0–4.5, the D4 claim "every policy has J > −∞", and controls C4.1 and C4.2, together with the D4 definitions they rest on;
- representation notes 19–27 and their equivalence lemmas;
- the fixes for findings R-1 to R-6 of `docs/REVIEW_M1_M2.md`, including the new endpoint `terminalLaw_of_wtc_of_finite`;
- gaps, axioms, build, and the file/line entries of THEOREM_MAP.

**Reference.** `MPC_Six_Theorems_Lean_Spec.md`, "Version 2026-12-09, revision 3" (spec:3, changelog at spec:4–5). The reviewer re-read the whole spec before starting. "spec:N" means line N of that file. Lean file paths are relative to `LeanMPCTheorems/`.

**Environment.** Lean 4.36.0 (commit `611c117`). Mathlib at tag `v4.36.0`, as pinned in `lake-manifest.json`.

**Constraints.** The reviewer changed no existing file. Every Lean check ran from a scratch file outside the repository that contains only `#print`, `#print axioms` and `#check` commands.

---

## 1. Verdict

| Check | Result |
|---|---|
| M3 statements | **All 14 entries match spec revision 3.** The hypotheses of 4.4 follow the revision 3 text: (i) assumes `RS_N`; (ii) does not assume `RS_N` but does assume `J(π_0) < ⊤`; (iii) assumes only that `RS_N` fails (§3). |
| D4 definitions | All match spec:249–278 (§4). |
| Representation notes 19–27 | Each one has a proved equivalence lemma or needs none (§5). |
| Fixes R-1 to R-6 | All were applied as recommended. The new endpoint `terminalLaw_of_wtc_of_finite` states the last sentence of Lemma 1.1(5) exactly (§6). |
| M1–M2 unchanged | The scratch file of the M1–M2 review was re-run. Its output (56 axiom lines and 40 elaborated statements) is byte-identical to the earlier run. |
| No gaps (spec §12.2) | None found (§7). |
| Axioms (spec §12.3) | `#print axioms` ran on all 66 declarations added since the M1–M2 review. 64 use exactly `propext`, `Classical.choice` and `Quot.sound`; the 2 state types of the controls use no axiom. `scripts/Audit.lean` passes on 165 declarations, and its output matches VALIDATION.md line for line (§8). |
| Build (spec §12.1) | `lake build` succeeds. All 10 source files re-elaborate with no error and no warning (§9). |
| THEOREM_MAP file/line entries | All 181 table entries and every prose reference are correct (§10). |

**M3 passes review.** None of the five findings affects a statement or a proof:
- one minor finding (audit coverage);
- two nits;
- two observations for the Leader.

## 2. Findings

| # | Severity | Summary |
|---|---|---|
| M3-1 | Minor (audit coverage, like R-3) | Seven declarations that THEOREM_MAP cites by name are not listed in `scripts/Audit.lean`. |
| M3-2 | Nit (consistency) | The D3 remark is an endpoint in THEOREM_MAP, a supporting declaration in `Audit.lean`, and counted among the endpoints in VALIDATION.md. |
| M3-3 | Nit (follow-up to R-2) | The module docstring of `Committed.lean` does not mention `rep_iff_of_le`. |
| M3-4 | Observation (Leader) | C4.1 and C4.2 are finite systems, but they are not proved by `decide`, and `decide` cannot work on them. |
| M3-5 | Observation (process) | The M3 "Reviewer record" in THEOREM_MAP was written before any independent review. |

### M3-1. Seven cited declarations are not in the audit list

- **Missing declarations:**

  | Declaration | Location | Cited at |
  |---|---|---|
  | `RobustProblem.Policy.J_leaf` | Robust/Policies.lean:76 | THEOREM_MAP.md:137 |
  | `RobustProblem.Policy.J_node` | Robust/Policies.lean:80 | THEOREM_MAP.md:137 |
  | `RobustProblem.Policy.firstInput_node` | Robust/Policies.lean:86 | THEOREM_MAP.md:138 |
  | `ereal_coe_sub_add` | Robust/Policies.lean:255 | THEOREM_MAP.md:252 |
  | `ereal_sub_add_le_sub_add` | Robust/Policies.lean:260 | THEOREM_MAP.md:252 |
  | `Controls.ERState` | Controls.lean:57 | THEOREM_MAP.md:144 |
  | `Controls.ER2State` | Controls.lean:170 | THEOREM_MAP.md:145 |

  The first three are the defining equations of `J` and of the first input, in the form the spec gives them (spec:269–270, 273). THEOREM_MAP cites them as such.
- **Where they are missing.** None of the seven appears in `auditEndpoints` or `auditSupport` (scripts/Audit.lean:20–122).
- **Reviewer check.** `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for the five lemmas. `ERState` and `ER2State` use no axiom (§8).
  - `collectAxioms` follows every dependency of a declaration, so the endpoints that use these lemmas are fully covered. The finding only concerns the declarations as THEOREM_MAP cites them, the same principle as R-3.
  - Eight more new declarations are not listed either: `value_le_J`, `le_value_iff`, `mem_Succ`, `mem_Rr`, `mem_feasible_of_value_lt_top`, `Policy.J_sub_add_lt_top`, `iSup_univ_bool` and `ER_value_succ`. THEOREM_MAP does not cite them, and all are clean (§8).
- **Recommendation (Prover).** Add the five lemmas to `auditSupport`; adding the two state types is optional. Then update the count in VALIDATION.md.

### M3-2. The D3 remark is classified inconsistently

- **THEOREM_MAP** lists `cl_iff_exists_terminalLaw` as an endpoint in its M2 table (THEOREM_MAP.md:79, "D3 remark (amended, A-2)").
- **`scripts/Audit.lean`** puts it in `auditSupport` (line 103), not in `auditEndpoints` (lines 20–61).
- **VALIDATION.md:67–68** says the 53 endpoints include "the D3 remark". In fact the 53 audited endpoints are exactly THEOREM_MAP's endpoint tables minus this declaration: 54 names there, 53 in `auditEndpoints`.
- **Impact.** The declaration is audited either way (it is clean), so nothing is unchecked; only the bookkeeping disagrees.
- **Recommendation.** Move it to `auditEndpoints`, which gives 54 endpoints and 111 supporting declarations, or correct VALIDATION.md:67–68.

### M3-3. The `Committed.lean` module docstring does not mention `rep_iff_of_le`

The module docstring (Committed.lean:22–25) explains the guard `i + 1 < N` and refers only to `mem_warmClass_iff_of_le`. The equivalence lemma for `Rep` added under R-2, `rep_iff_of_le` (Committed.lean:116), is cited in THEOREM_MAP note 13 but not in this docstring.

**Recommendation.** Mention both lemmas in the docstring. This is a comment-only change.

### M3-4. C4.1 and C4.2 are not proved by `decide`

- **The rule.** spec:415 says the controls are proved "by `decide` where the instance is finite", and CLAUDE.md:35–36 says "by `decide` for finite instances".
- **The systems are finite.** E_R has 4 states and the C4.2 system has 3; both have one input (`Unit`) and two disturbances (`Bool`).
- **How they are proved.** C4_1 (Controls.lean:155) and C4_2 (Controls.lean:188) are proved by computing the values with the robust Bellman equation. Neither proof uses `decide`.
- **Why `decide` cannot work.** The facts are statements about `V^r_N = ⨅_{π : Policy N x} J(π)`: an infimum in `EReal` over a type of policies, which is noncomputable. Equalities and inequalities in `EReal` are decided only through classical instances, which the kernel cannot evaluate.
- **Assessment.** Nothing is wrong with the controls: they state exactly the facts of spec:426–427, and they guard `J`, `V^r`, `Σ_1`, `RS_1` and `P_1` against vacuity.
- **Recommendation (Leader).** Either reword the rule as "by `decide` where the facts are decidable", or record that C4.1 and C4.2 are accepted as proved.

### M3-5. The M3 "Reviewer record" predates any independent review

- **The record.** THEOREM_MAP.md:291–307 ("**M3 (2026-12-09).** Every M3 definition and endpoint was printed …") is written as a reviewer record. It existed before this review, so it is the implementer's own check.
- **Assessment.** Its content agrees with this review.
- **Recommendation.** Add a pointer to `docs/REVIEW_M3.md`, as was done for M1–M2 at THEOREM_MAP.md:258. Under CLAUDE.md's "Reviewer" role, the record should then refer to this file.

---

## 3. M3 entries: Lean statement against spec revision 3

**Method.** Each entry's elaborated type (`#check @name`) was compared with the spec text. "Exact" means the same quantifiers, the same hypotheses and the same conclusion; encodings refer to the notes in §5.

The Lean statements are proved, so they hold in every degenerate case: `N = 1`, empty `U`, empty `X^r_N`, and `J = ⊤` caused by an unbounded worst case.

| Item (spec line) | Declaration | File:line | Verdict | Remarks |
|---|---|---|---|---|
| D4, "every policy has J > −∞" (272) | `RobustProblem.Policy.bot_lt_J` | Robust/Policies.lean:106 | exact | holds for every `N`, `x` and `π` |
| 4.0, robust Bellman (281) | `Robust.value_succ` | Robust/Policies.lean:270 | exact | holds for every `N`, with no `N ≥ 1` hypothesis, as in the spec; infimum over the `u` with `(x,u) ∈ Z`, supremum over `w ∈ W(x,u)`, in `EReal` |
| 4.1 (282) | `Robust.rs_iff_sigma` | Robust/MinMax.lean:124 | exact | `N ≥ 1` is `[NeZero N]` (note 19) |
| 4.2, `P_N ⇒ Σ_N` (283) | `Robust.pointwise_imp_sigma` | Robust/MinMax.lean:181 | exact | |
| 4.2, deterministic case, `Σ_N ⇔ P_N` (283) | `Robust.sigma_iff_pointwise_of_det` | Robust/MinMax.lean:185 | exact | "there is `g` with `Succ(x,u) = {g(x,u)}` on `Z`" becomes the arguments `(g, hg)` (note 24) |
| 4.2, deterministic case, `RS_N ⇔ S_N(P_g)` (283) | `Robust.rs_iff_shiftProp_of_det` | Robust/MinMax.lean:197 | exact | `P_g` is `detProblem g` (MinMax.lean:39), which is `(X, U, g, Z, ℓ, V_f, X_f)`, checked with `#print` |
| 4.2, "in general `Σ_N` does not imply `P_N`" (283) | `Controls.C4_1`, `Controls.C4_2` | Controls.lean:155, 188 | witnessed | both controls prove `Σ_1 ∧ ¬P_1`, which is how the spec refers to this claim |
| 4.3, the chain (284) | `Robust.sigma_chain` | Robust/MinMax.lean:211 | exact | the two implications as a conjunction (note 25) |
| 4.3, `RS_N ⇒ RS_{N+1}` (284) | `Robust.rs_succ` | Robust/MinMax.lean:220 | exact | |
| 4.4(i) (285–288) | `Robust.closedLoop_exists` | Robust/MinMax.lean:228 | exact | Hypotheses: `RS_N`, `π₀` with `J(π₀) < ⊤`, a disturbance rule `ω` (`IsDisturbanceRule ω`), and `∀ k, 0 < ε k`. The sequences start at `(x₀, π₀)` as an equality in `Σ y, Policy N y` (note 21). For every `k`: `x_{k+1} = f(x_k, u_k, ω_k(x_k,u_k))` and the descent inequality, with `u_k = (π k).firstInput` |
| 4.4(ii) (289–291) | `Robust.closedLoop_bound` | Robust/MinMax.lean:269 | exact | **no `RS_N` hypothesis.** Hypotheses: `∀ k, 0 < ε k`, `J(π 0) < ⊤`, and, for every `k`, some `w ∈ W(x_k,u_k)` with `x_{k+1} = f(x_k,u_k,w)` plus the descent inequality. First conclusion: `(x_k,u_k) ∈ Z ∧ x_k ∈ X^r_N` for every `k`, and the sum bound for every `K` (in `EReal`, note 22). Second conclusion, under `ℓ ≥ 0`, `V_f ≥ 0` and summable `ε`: summability, and `σ(x_k) → 0` |
| 4.4(iii) (292) | `Robust.closedLoop_converse` | Robust/MinMax.lean:320 | exact | the only hypotheses are `[NeZero N]` and `¬RS_N`; "`π₀ = node u₀ σ₀`" is encoded through `firstInput` (note 20) |
| 4.5 (293) | `Robust.sigma_iff_rsf` | Robust/MinMax.lean:331 | exact | `ℓ ≡ 0` is `∀ x u, ℓ x u = 0`; `V_f ≡ 0` is `∀ x, V_f x = 0` |
| C4.1 (426) | `Controls.C4_1` | Controls.lean:155 | exact | `V^r_0`, `V^r_1` and `V^r_2` on `(x, y₁, y₂, s)` as in the spec; `Σ_1` and `RS_1` hold; `P_1` fails at `y₂` (stated as `y₂ ∈ R^r ∧ ¬ V^r_1(y₂) ≤ V^r_0(y₂)`, plus `¬P_1`). System `ER` (Controls.lean:64), checked with `#print` |
| C4.2 (427) | `Controls.C4_2` | Controls.lean:188 | exact | `Σ_1 ∧ ¬P_1`. System `ER2` (Controls.lean:175): `Z = {(x, ())}`, `X_f = {y₂}`, `ℓ ≡ 0`, `V_f ≡ 0`, checked with `#print` |

**Other checks:**
- No M3 statement carries a finiteness, sign or decidability hypothesis. The only sign hypotheses are the spec's own `ℓ ≥ 0` and `V_f ≥ 0` in the second part of 4.4(ii), and `ℓ ≡ 0`, `V_f ≡ 0` in 4.5.
- Every entry has a docstring with its item number.
- The theorem names are the defaults of spec §11 (spec:462–464), in namespace `MPC.Robust`.

## 4. D4 definitions

| Spec (line) | Declaration | File:line | Verdict |
|---|---|---|---|
| `RobustProblem` (251–258) | `RobustProblem` | Robust/Policies.lean:32 | matches: the same seven fields with the same types (checked with `#print`) |
| `Policy` (261–265) | `RobustProblem.Policy` | Robust/Policies.lean:55 | matches: the same constructors `leaf` and `node` and the same universe `Type (max u v w)`. It lives in the namespace `MPC.RobustProblem` (so that `P.Policy` works); THEOREM_MAP.md:136 records the full name |
| `J` (268–270) | `Policy.J`, with the equations `J_leaf` and `J_node` | Robust/Policies.lean:66, 76, 80 | matches; both equations hold by `rfl` |
| first input (273) | `Policy.firstInput`, with the equation `firstInput_node` | Robust/Policies.lean:71, 86 | matches; for `N = 0` the leaf case is excluded by `NeZero` |
| `V^r_N`, `X^r_N` (273) | `value`, `feasible` | Robust/Policies.lean:144, 148 | match: `⨅ π, J π` and `{x \| Nonempty (Policy N x)}` |
| `Succ`, `R^r` (267) | `Succ`, `Rr` | Robust/Policies.lean:152, 156 | match: `f x u '' W(x,u)` and `⋃ p ∈ Z, Succ p.1 p.2` |
| `RS_N` (274) | `RS` | Robust/Policies.lean:162 | matches: the `NeZero N` instance of `RS` is the one passed to `firstInput` (checked with `pp.explicit`); `δ` is real and coerced to `EReal` |
| `Σ_N`, `P_N`, `RSF_N` (275–277) | `SigmaCond`, `Pointwise`, `RSF` | Robust/Policies.lean:169, 175, 179 | match; `N − 1` is subtraction in ℕ, under `[NeZero N]` (note 19) |
| disturbance rule (278) | `IsDisturbanceRule` | Robust/Policies.lean:184 | matches: `ω_k(x,u) ∈ W(x,u)` only for `(x,u) ∈ Z` (note 26) |
| `P_g` (283) | `detProblem` | Robust/MinMax.lean:39 | matches |

## 5. Representation notes 19–27

| Note | Change | Equivalence lemma (file:line) | Verdict |
|---|---|---|---|
| 19 | `N ≥ 1` in D4 and 4.1–4.5 is `[NeZero N]`; `N − 1` is subtraction in ℕ | `neZero_iff_one_le` (Basic/Properties.lean:28, note 1). `N − 1` needs no lemma: it is the predecessor of `N` when `N ≥ 1` | ok |
| 20 | "every `π = node u σ`" becomes "every `π`" with `u = π.firstInput` | `rs_succ_iff` (Robust/MinMax.lean:47) states `RS_{M+1}` literally with `node u hu σ`. `Policy.exists_eq_node` (Robust/Policies.lean:98) shows that every `π : Policy (M+1) x` equals `node π.firstInput hu σ` | ok. For 4.4(iii) the literal "`π₀ = node u₀ σ₀`" form follows in one step from `exists_eq_node` and `firstInput_node`. A separate lemma for it is optional |
| 21 | sequences are `x : ℕ → X` and `π : ∀ k, Policy N (x k)`; the start is `⟨x 0, π 0⟩ = ⟨x₀, π₀⟩` in `Σ y, Policy N y` | `Sigma.mk.inj_iff : ⟨a₁, b₁⟩ = ⟨a₂, b₂⟩ ↔ a₁ = a₂ ∧ b₁ ≍ b₂` (checked with `#check`) | ok. THEOREM_MAP calls this lemma a Mathlib lemma; it is available through the project's imports, which is all that matters |
| 22 | in 4.4(ii), "for all `k` and `K`" is a conjunction; the sum bound is in `EReal`; "for some `w_k`" is `∃ w ∈ W(x_k,u_k)` inside `∀ k` | none needed: `J` takes values in `EReal` (D4), and `J(π_K)` is shown finite inside the proof | ok |
| 23 | names `SigmaCond`, `Pointwise`, `detProblem`; `J` is kept | none | ok: the spec gives these definitions no Lean names |
| 24 | the existential "there is `g`" becomes the arguments `(g, hg)` | none needed: for `Σ_N ⇔ P_N` this is currying, and `RS_N ⇔ S_N(P_g)` mentions `g` | ok |
| 25 | the 4.3 chain is a conjunction of two implications | none | ok |
| 26 | disturbance rules are constrained only on `Z` | none: this is the literal text of D4 | ok |
| 27 | C4.1/C4.2: `U = Unit`, `W = Bool` with `W(x,u) = Bool`; in C4.1 `V_f(x) = 0` (unspecified by the spec, irrelevant since `x ∉ X_f`); in C4.2 `Z = {(x, ())}` | none: these model the systems of spec:426–427, and both `#print` outputs agree with the spec | ok |

## 6. Fixes for R-1 to R-6 of `docs/REVIEW_M1_M2.md`

| Finding | Recommendation | What was done (file:line) | Verdict |
|---|---|---|---|
| R-1 | revision marker and changelog for the spec; reclassify D-1/D-2 as amendments; update the docs and four docstrings | spec:3–5 (revision 3, with changelog). THEOREM_MAP.md:3 cites revision 3. THEOREM_MAP.md:23–33 is now "Spec amendments" (A-1, A-2), with counterexamples at Ladder/Rungs.lean:448 and Terminal/Reached.lean:241 (lines checked). THEOREM_MAP.md:62 and :79 say "exact (spec amended in revision 2)". README.md:48, 56; CLAUDE.md:61–62; VALIDATION.md:70–71. Docstrings at Ladder/Rungs.lean:20–22 and 394–399, and at Terminal/Reached.lean:16–18 and 222–224. The only remaining "D-1/D-2" is the historical note at THEOREM_MAP.md:261 | **done** |
| R-2 | add an equivalence lemma for `Rep` | `Problem.rep_iff_of_le` (Committed.lean:116): `b ≤ N → (Rep N b ↔ D2 text with ∀ i (hib : i + 1 < b), and no i + 1 < N guard)`. Cited in note 13 (THEOREM_MAP.md:184–190); in `auditSupport` (Audit.lean:97); axioms clean | **done** (module docstring: M3-3) |
| R-3 | put the four cited equivalence lemmas in the audit | Audit.lean:70–71 (`prefixState_zero`, `prefixState_succ_of_lt`, `mem_feasible_iff`, `feasibilityOnly_eq_self`), plus `rep_iff_of_le` at :97. VALIDATION.md count updated to 165, which the live run confirms | **done** (new cases: M3-1) |
| R-4 | reword the check of `attained_of_wtc_of_finite`, or add a corollary | Spec revision 3 makes the finite case a separate sentence (spec:164). New endpoint `terminalLaw_of_wtc_of_finite` (Ladder/Rungs.lean:440), listed in spec §11 (spec:449), THEOREM_MAP.md:63 and Audit.lean:35. `attained_of_wtc_of_finite` (Ladder/Rungs.lean:427) is now an auxiliary lemma (THEOREM_MAP.md:245), with an accurate docstring | **done**; see the check below |
| R-5 | the Leader decides on the deferred controls | spec:507–517 assigns controls to milestones: C3.1 in M2; C4.1 and C4.2 in M3; C1.1–C1.4 and C2.1 in M4. spec:494 says the Leader merges once the controls *assigned to the milestone* pass. THEOREM_MAP.md:11–21 and VALIDATION.md:251–261 follow this plan | **done** |
| R-6 | fix the wording "ℕ-valued" | VALIDATION.md:74: "Six D1 definitions use no axiom." (6 confirmed by the live audit) | **done** |
| (§10 of that review) | add a pointer from the THEOREM_MAP reviewer record | THEOREM_MAP.md:258–268 | **done** |

**`terminalLaw_of_wtc_of_finite` against the last sentence of Lemma 1.1(5).**

| | |
|---|---|
| Spec (spec:164) | "In particular, if U is finite and nonempty, then WTC_N implies that some κ_f satisfies (4)–(6) on X_f ∩ R_N." |
| Lean (`#check`) | `∀ {X U} (P : Problem X U) [Finite U] [Nonempty U] (N : ℕ), P.WTC N → ∃ κf, P.TerminalLaw κf (P.Xf ∩ P.reach N)` |

**Verdict: exact.**
- The only hypotheses are the ones the sentence names: `U` finite, `U` nonempty, and `WTC_N`.
- `N` ranges over ℕ, as in Lemma 1.1(5).
- The conclusion is the conclusion of the converse.
- The docstring says "Lemma 1.1(5), finite case".
- The axioms are clean.
- The proof combines `terminalLaw_of_wtc_of_attained` with `attained_of_wtc_of_finite`, so it rests on the revision 2 amendment.

## 7. No gaps (spec §12.2)

Run from the project root:

```
grep -rnwE "sorry|admit|native_decide|implemented_by|unsafe|axiom" LeanMPCTheorems LeanMPCTheorems.lean scripts
grep -rniE "sorry|admit|native|implemented_by|unsafe|axiom" LeanMPCTheorems LeanMPCTheorems.lean scripts
grep -rnE "\bopaque\b|@\[extern|\bextern\b|set_option|\bmacro\b|\belab\b|\bsyntax\b|debug\.|skipKernel|ofReduceBool|trustCompiler|partial def|@\[csimp|run_tac|\bdecide\b" LeanMPCTheorems LeanMPCTheorems.lean scripts
```

**Results.**
- The first two searches match only in `scripts/Audit.lean`: the doc comment (lines 4–8), the call to `collectAxioms` (line 128), and message strings (lines 133–136). None of these is a declaration.
- The third search finds nothing.
- The Robust modules contain no `Decidable`, `Fintype`, `Finite` or `Nonempty` assumption. The only `Nonempty` there is the definition of `X^r_N` (Robust/Policies.lean:149).

## 8. Axioms (spec §12.3)

**Project audit.**
- `lake env lean scripts/Audit.lean` exits with code 0 and ends with `axiom audit passed: 53 endpoints and 112 supporting declarations use only propext, Classical.choice, Quot.sound`.
- Breakdown: 158 declarations use `[propext, Classical.choice, Quot.sound]`, one uses `[propext]`, and six use none. This is what VALIDATION.md:73–74 says.
- The 165 `ok` lines and the final line are identical to the output recorded in VALIDATION.md:79–244.

**Independent `#print axioms`.** These are the 66 declarations added since the M1–M2 review: 35 in Robust/Policies.lean, 16 in Robust/MinMax.lean, 13 in Controls.lean, plus `rep_iff_of_le` and `terminalLaw_of_wtc_of_finite`. The run used `lake env lean <scratch file>` from the project root and exited with code 0.

```
'MPC.RobustProblem' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.Policy' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.Policy.J' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.Policy.firstInput' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.Policy.J_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.Policy.J_node' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.Policy.firstInput_node' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.Policy.firstInput_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.Policy.exists_eq_node' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.Policy.bot_lt_J' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.Policy.J_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.Policy.J_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.value' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.Succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.Rr' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.RS' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.SigmaCond' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.Pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.RSF' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.IsDisturbanceRule' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.value_le_J' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.le_value_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.value_zero_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.value_zero_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.value_eq_top_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.mem_feasible_of_value_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.mem_Succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.mem_Rr' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.exists_family_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.ereal_le_of_forall_real_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.ereal_le_coe_add_of_forall_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.ereal_coe_sub_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.ereal_sub_add_le_sub_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Robust.value_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.detProblem' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.rs_succ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.Policy.J_sub_add_lt_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.iSup_of_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.value_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.RobustProblem.Rr_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Robust.rs_iff_sigma' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Robust.pointwise_imp_sigma' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Robust.sigma_iff_pointwise_of_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Robust.rs_iff_shiftProp_of_det' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Robust.sigma_chain' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Robust.rs_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Robust.closedLoop_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Robust.closedLoop_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Robust.closedLoop_converse' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Robust.sigma_iff_rsf' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.iSup_univ_bool' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.value_succ_unit_bool' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.ERState' does not depend on any axioms
'MPC.Controls.ER' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.ER_value_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.ER_value_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.ER_value_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.ER_value_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.ER_sigma_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C4_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.ER2State' does not depend on any axioms
'MPC.Controls.ER2' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C4_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.rep_iff_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.terminalLaw_of_wtc_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**M1–M2 regression check.** The scratch file of the M1–M2 review (56 `#print axioms` and 40 `#check` commands) was run again. Its output is byte-identical to the earlier run. So none of the M1–M2 statements checked then has changed, and neither have their axioms, even though `Ladder/Rungs.lean`, `Committed.lean` and `Terminal/Reached.lean` were edited and their line numbers shifted.

## 9. Build (spec §12.1)

- `lake build`: `Build completed successfully (3184 jobs)`. The build was already up to date, and no warning was replayed.
- Fresh elaboration of each source file with `lake env lean <file>`: exit code 0 and no messages for all 10 files:
  - `Basic/Problem.lean`, `Basic/Lemma0.lean`, `Basic/Properties.lean`;
  - `Ladder/Rungs.lean`, `Committed.lean`, `Terminal/Reached.lean`;
  - `Robust/Policies.lean`, `Robust/MinMax.lean`, `Controls.lean`;
  - `LeanMPCTheorems.lean`.
- The reviewer did not delete build outputs, so no clean rebuild was made. VALIDATION.md:32–48 records the Prover's clean rebuild.

## 10. File/line entries of THEOREM_MAP

- **Tables.** A script compared every file/line entry with the declaration lines in the sources: 181 entries in the endpoint, definition and auxiliary-lemma tables, including the line numbers given in parentheses (for example `66 (76, 80)` for `J`, `J_leaf` and `J_node`).
  - All entries are correct.
  - Four names the script flagged at lines 68 and 91 are not declarations. They are the words `U`, `N`, `s` and `P_g` in the "Statement check" text; the declarations on those rows matched.
- **Prose references.** The references in notes 1–27 were checked by grep: Rungs.lean:77, 132, 145, 156; Committed.lean:109, 116, 126; MinMax.lean:47; Policies.lean:98; and the unchanged Basic/* references. The counterexample references in the amendment table were checked the same way: Rungs.lean:448 and Reached.lean:241. All are correct.

## 11. Requested actions

The task instructions said not to edit existing files, so the actions below are left to the owners named.

| Owner | Action | Finding |
|---|---|---|
| Prover | Add `J_leaf`, `J_node`, `firstInput_node`, `ereal_coe_sub_add` and `ereal_sub_add_le_sub_add` to `auditSupport` (`ERState` and `ER2State` are optional). | M3-1 |
| Prover | Move `cl_iff_exists_terminalLaw` to `auditEndpoints`, or correct VALIDATION.md:67–68. | M3-2 |
| Prover | Cite `rep_iff_of_le` in the module docstring of Committed.lean (lines 22–25). | M3-3 |
| Leader | Reword the `decide` rule in spec:415 and CLAUDE.md:35–36, or record C4.1 and C4.2 as accepted. | M3-4 |
| Leader / Prover | Point THEOREM_MAP's M3 reviewer record (lines 291–307) to this file. | M3-5 |
| Prover | After M3-1 and M3-2: re-run the audit and update the counts in VALIDATION.md. | — |
