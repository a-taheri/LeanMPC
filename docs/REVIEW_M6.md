# Review of milestone M6

Reviewer report (spec §13, role *Reviewer*), 2026-12-09.

**Scope.** This review covers:
- the nine M6 entries of `docs/THEOREM_MAP.md`: the eight declarations for Theorem 3.6 (a)–(c) and control C3.2;
- the definitions those entries rest on: the Example 1 system, `P[S]`, `q`, `q_∞` and `p_N`;
- representation notes 36–39 and their equivalence lemmas, including the extra value `q 0 = 0` and `q_∞` defined as a supremum;
- the fixes for M5-1 to M5-3 of `docs/REVIEW_M5.md`, and whether spec revision 5 now places 1.4(iii) where THEOREM_MAP records it;
- gaps, axioms, build, THEOREM_MAP file/line entries, agreement of Audit.lean, THEOREM_MAP and VALIDATION, and a re-run of the earlier scratch files.

**Reference.** `MPC_Six_Theorems_Lean_Spec.md`, "Version 2026-12-09, revision 5" (spec:3, changelog at spec:4–7). The reviewer re-read the whole spec before starting.
- Revision 5 changes no statement of M1–M6.
- For 3.6 it only marks the remark on `U = [0,1/4]` as not a Lean target (spec:243).

"spec:N" means line N of that file. Lean file paths are relative to `LeanMPCTheorems/`.

**Environment.** Lean 4.36.0 (commit `611c117`). Mathlib at tag `v4.36.0`, as pinned in `lake-manifest.json`.

**Constraints.** The reviewer changed no existing file. Every Lean check ran from a scratch file outside the repository that contains only `#print`, `#print axioms` and `#check` commands.

---

## 1. Verdict

| Check | Result |
|---|---|
| M6 statements | **All nine entries match spec revision 5** (§3). Every point of the task holds (§3.1): `X_N = [−√q_N, √q_N]` for every `N ≥ 1`; `q_∞` is the unique positive solution and the limit; the open interval in (a); the uniqueness of the zero plan in (b); and, in (c), `N ≥ 4`, `N − 3` leading zeros, the closed loop of D0.8 with `κ_f ≡ 0` for `P[[0,1]]`, and the cost equality |
| C3.2 | States all five facts of spec:428 (§3.2). |
| Definitions | The Example 1 system, `P[S]`, `q`, `q_∞` and `p_N` match the spec, as checked with `#print` (§4). |
| Representation notes 36–39 | Each one has a proved equivalence lemma or needs none (§5). |
| Fixes M5-1 to M5-3 | All three were applied. Revision 5 places 1.4(iii) in Ladder/Realisation (spec:66–67, 456–457, 521), which is where THEOREM_MAP records it (§6). |
| Endpoint list and counts | Audit.lean, THEOREM_MAP and VALIDATION agree: 85 endpoints and 206 supporting declarations, 291 in all (§6.1). |
| M1–M5 unchanged | All four earlier scratch files were run again, and their outputs are byte-identical to the earlier runs (§8). |
| No gaps (spec §12.2) | None found (§7). |
| Axioms (spec §12.3) | `#print axioms` ran on all 48 declarations added since the M5 review; all 48 use exactly `[propext, Classical.choice, Quot.sound]`. The audit passes, and its output matches VALIDATION.md line for line (§8). |
| Build (spec §12.1) | `lake build` succeeds. All 14 source files re-elaborate with no error and no warning (§9). |
| THEOREM_MAP file/line entries | All correct, including the Controls.lean entries, which moved by one line (§10). |

**M6 passes review.** Neither of the two findings affects a statement or a proof:
- one documentation finding (the docs still cite spec revision 4);
- one nit.

## 2. Findings

| # | Severity | Summary |
|---|---|---|
| M6-1 | Documentation (as R-1) | The docs cite spec revision 4 and still describe the placement of 1.4(iii) as a pending spec change, but revision 5 has made it. |
| M6-2 | Nit (wording) | THEOREM_MAP calls `q_strictMono` "exact", although its own note 37 says the statement is stronger. |

### M6-1. The docs still cite spec revision 4

- **Timing.** The spec was modified at 18:57 (revision 5). THEOREM_MAP.md was last modified at 18:46, and VALIDATION.md, CLAUDE.md and README.md at 18:50. This is the same situation as R-1 of `REVIEW_M1_M2.md`.
- **Effect on statements.** None: revision 5 changes no M1–M6 statement.
- **Which lines need updating.**
  - THEOREM_MAP.md:3 and :9 cite "revision 4".
  - THEOREM_MAP.md:133 (1.4(iii) row) says "module Ladder/Realisation instead of Ladder/Onsets (note 34)".
  - THEOREM_MAP.md:320–325 (note 34) says "Spec §11 places `onset_pair_realised` in Ladder/Onsets" and "the spec text (§2, §11, §13) will be updated at the next revision, before M7".
  - THEOREM_MAP.md:442–443 (M5-3 resolution) says "the spec text will be updated at the next revision, before M7".
  - All three of these are now done: spec:66–67, 456–457 and 521 place 1.4(iii) in Ladder/Realisation.
  - THEOREM_MAP.md:337–338 (note 36) quotes the revision 4 wording of the 3.6 remark ("equivalent to `U = [0,1/4]` with `Z = X × U`"). Revision 5 rewords it and marks it "not a Lean target" (spec:243). The note's conclusion, that the remark is not formalised, now agrees with the spec.
  - VALIDATION.md:4, :71, :389 and :406 cite "revision 4".
  - CLAUDE.md:45 and :50 cite "revision 4". CLAUDE.md:62 (the M7 row) lacks revision 5's "presentations of D5.3" (spec:523), the new endpoint `DualRail.exists_presentation` (spec:475).
  - README.md:48 cites "revision 4".
  - Controls.lean:13 (module docstring) cites "spec §13 (revision 4)".
- **Not stale.** The comments at Audit.lean:66, :68 and THEOREM_MAP.md:400 cite revision 4 as the revision that introduced a rule. They are historical and correct.
- **Recommendation (Prover).**
  - Cite revision 5.
  - Reword THEOREM_MAP.md:133, note 34 and the M5-3 resolution to say that spec revision 5 places 1.4(iii) in Ladder/Realisation, after the decision accepted under M5-3.
  - Update the quotation in note 36 and the M7 row of CLAUDE.md.

### M6-2. `q_strictMono` is called "exact" but is stronger

- **The row.** THEOREM_MAP.md:141 gives `q_strictMono` the Prover's note "exact (note 37)".
- **The statement.** It is `StrictMono q` for `q : ℕ → ℝ`, which also asserts `q 0 < q 1`, where `q 0 = 0` is a value outside the spec's sequence `(q_N)_{N≥1}`.
- **Assessment.** Note 37 (THEOREM_MAP.md:339–345) rightly says that the extra value "only makes the statements stronger". The statement is correct and implies the spec's claim. Only the label is inconsistent: the analogous 2.3 remark (THEOREM_MAP.md:68) is labelled "stronger".
- **Recommendation (Prover).** Label the row "stronger (also `q_0 < q_1`; note 37)".

---

## 3. M6 entries: Lean statement against spec revision 5

**Method.** Each entry's elaborated type was printed with `#check @name`; `closedLoop` and `q_tendsto` were printed again with `pp.explicit`. Each was then compared with spec:243–246 and spec:428.

### 3.1 Theorem 3.6

| Item (spec line) | Declaration | File:line | Elaborated statement | Verdict |
|---|---|---|---|---|
| (a) `R = (−∞,0]`, `S ∩ R = {0}` for `S = [0,1]` (244) | `Example1.reach_eq` | Terminal/Example1.lean:160 | `problem.R = Iic 0 ∧ Icc 0 1 ∩ problem.R = {0}` | exact. `R` does not depend on the terminal set (`Problem.reach_withTerminal`, Terminal/Reached.lean:103), so it is `R` of every `P[S]` |
| (a) `X_N = [−√q_N, √q_N]` for `P[[0,1]]` (244) | `Example1.feasible_eq` | Terminal/Example1.lean:217 | `∀ N, 1 ≤ N → (problem.withTerminal (Icc 0 1)).feasible N = Icc (−√(q N)) (√(q N))` | exact, **for every `N ≥ 1`** |
| (a) `(q_N)` strictly increasing (244) | `Example1.q_strictMono` | Terminal/Example1.lean:225 | `StrictMono q` | stronger than the spec, and implies it (M6-2, note 37) |
| (a) convergence to the unique positive solution `q_∞` of `q = 1/4 + q^{1/4}` (244) | `Example1.q_tendsto` | Terminal/Example1.lean:230 | `(0 < qInf ∧ qInf = 1/4 + √√qInf ∧ ∀ r, 0 < r → r = 1/4 + √√r → r = qInf) ∧ Tendsto q atTop (𝓝 qInf)` | exact. `q_∞` is shown to be a positive solution, to be equal to every positive solution (uniqueness), and to be the limit of `q` |
| (a) `⋃_{N≥1} X_N = (−√q_∞, √q_∞)` (244) | `Example1.iUnion_feasible` | Terminal/Example1.lean:236 | `⋃ N, ⋃ (_ : 1 ≤ N), (problem.withTerminal (Icc 0 1)).feasible N = Ioo (−√qInf) (√qInf)` | exact: the union is over `N ≥ 1`, and the interval is the **open** interval `Ioo` |
| (b) `CL(ℝ)` with `κ_f ≡ 0`; `W* = C* = ℝ` (245) | `Example1.classical` | Terminal/Example1.lean:256 | `problem.CL univ ∧ (problem.withTerminal univ).TerminalLaw (fun _ => 0) univ ∧ problem.wStar = univ ∧ problem.cStar = univ` | exact (note 38): `κ_f ≡ 0` satisfies (4)–(6) on ℝ for `P[ℝ]` |
| (b) `P[ℝ]`, every `N ≥ 1`: `X_N = ℝ`, `V_N ≡ 0`, the zero plan is the unique optimal plan (245) | `Example1.zero_unique_optimal` | Terminal/Example1.lean:286 | `∀ N, 1 ≤ N → feasible N = univ ∧ (∀ x, value N x = 0) ∧ ∀ x, 0 ∈ admSet N x ∧ ↑(cost N x 0) = value N x ∧ ∀ u ∈ admSet N x, ↑(cost N x u) = value N x → u = 0` | exact: existence (`0 ∈ A_N(x)`, optimal) **and uniqueness** (every optimal admissible `u` is `0`), for every `x` |
| (c) (246) | `Example1.closedLoop` | Terminal/Example1.lean:396 | `∀ M, 3 ≤ M → ∀ (x : ℕ → ℝ) (u : ℕ → Fin (M+1) → ℝ), (∀ k, x k = −1) → (∀ k, u k = pPlan (M+1)) → (problem.withTerminal (Icc 0 1)).IsClosedLoop M (fun _ => 0) x u ∧ ∀ k, cost (M+1) (x (k+1)) (u (k+1)) = cost (M+1) (x (k+1)) (shiftedPlan M (fun _ => 0) (x k) (u k)) ∧ ℓ (x k) (u k 0) = 0` | exact (note 39); see the points below |

**Theorem 3.6(c), point by point:**
- **`N ≥ 4`.** The horizon is `N = M + 1` with `3 ≤ M`, as in D0.8 (note 2).
- **`p_N` has `N − 3` leading zeros.** `pPlan N i` is `0` exactly when `i + 3 < N`, that is for `i = 0, …, N − 4`: these are the `N − 3` leading zeros. It is `1/4` for `i = N − 3, N − 2` and `(17/256)⁴` for `i = N − 1` (§4).
- **The closed-loop sequence.** It is `IsClosedLoop` of D0.8 (Basic/Properties.lean:136), printed above, with `κ_f = fun _ => 0` for `P[[0,1]] = problem.withTerminal (Icc 0 1)`.
- **The sequences `x_k ≡ −1`, `u_k ≡ p_N`.** They are stated as any `x`, `u` with `x k = −1` and `u k = p_N` for all `k`. This is the same as the two constant sequences, by function extensionality.
- **The cost equality.** `J_N(x_{k+1},u_{k+1}) = J_N(x_{k+1},u_k⁺)` with `u_k⁺ = shiftedPlan M κ_f (x k) (u k)`, the shift at `x_k` (D0.8).
- **The stage cost.** `ℓ(x_k,u_k 0) = 0` for every `k`.

**Hand check.** The reviewer recomputed the trajectory:
- `f(−1,0) = −1`, `f(−1,1/4) = −(1 − 1/4)² = −9/16`, `f(−9/16,1/4) = −(81/256 − 64/256)² = −289/65536`, and `f(−289/65536,(17/256)⁴) = 0 ∈ [0,1]`.
- The shifted plan `(0,…,0,1/4,1/4,(17/256)⁴,0)`, with `N − 4` zeros in front, stays admissible at `−1` (the last step is `f(0,0) = 0`) and has the same cost `2/16 + (17/256)⁸`.

**Other checks:**
- Every entry has a docstring with its item number.
- The names are the defaults of spec §11 (spec:466).
- No statement carries a hypothesis that the spec does not list.

### 3.2 Control C3.2

| Fact of spec:428 | Lean conjunct of `Controls.C3_2` (Controls.lean:419) |
|---|---|
| `f(−1,0) = −1` | `Example1.problem.f (−1) 0 = −1` |
| `f(−1,1/4) = −9/16` | `Example1.problem.f (−1) (1/4) = −9/16` |
| `f(−9/16,1/4) = −289/65536` | `Example1.problem.f (−9/16) (1/4) = −289/65536` |
| `f(−289/65536,(17/256)⁴) = 0` | `Example1.problem.f (−289/65536) ((17/256)^4) = 0` |
| `X_1 = [−1/2, 1/2]` for `P[[0,1]]` | `(Example1.problem.withTerminal (Icc 0 1)).feasible 1 = Icc (−1/2) (1/2)`, where `−1 / 2` parses as `(−1)/2` |

**Verdict: exact.**
- `f` is the same for every `P[S]` (`f_eq`, Terminal/Example1.lean:46).
- The control guards `f`, the terminal set of `P[[0,1]]`, `X_N` and `q_1` against vacuity.
- The 3.6 theorems are also the first concrete use of `IsClosedLoop` and `shiftedPlan` (D0.8) beyond the sanity lemmas of M1.

## 4. Definitions

| Spec (line) | Declaration | File:line | Verdict (checked with `#print`) |
|---|---|---|---|
| Example 1 system (243) | `Example1.problem` | Terminal/Example1.lean:33 | matches: `f x u = −(x² − u)²`, `Z = {p \| 0 ≤ p.2 ∧ p.2 ≤ 1/4}`, `ℓ x u = u²`, `V_f ≡ 0`. The terminal set `Set.univ` is irrelevant (note 36) |
| `P[S]` (229) | `Problem.withTerminal` | Terminal/Reached.lean:32 | matches; unchanged since M2 |
| `q_N` (243) | `Example1.q` | Terminal/Example1.lean:59 | `q 0 = 0` and `q (n+1) = 1/4 + √(√(q n))`, so `q_1 = 1/4` and `q_{N+1} = 1/4 + q_N^{1/4}` with `q^{1/4} = √√q`, as in the spec (note 37) |
| `q_∞` (244) | `Example1.qInf` | Terminal/Example1.lean:96 | `⨆ n, q n`. The spec *defines* `q_∞` as the unique positive solution of `q = 1/4 + q^{1/4}`; `q_tendsto` proves that `qInf` is exactly that solution (note 37) |
| `p_N` (246) | `Example1.pPlan` | Terminal/Example1.lean:317 | `fun i => if i + 3 < N then 0 else if i + 1 < N then 1/4 else (17/256)^4`; for `N ≥ 4` this is `(0,…,0,1/4,1/4,(17/256)⁴)` with `N − 3` zeros |
| D0.8 | `Problem.shiftedPlan`, `Problem.IsClosedLoop` | Basic/Properties.lean:130, 136 | match; unchanged since M1 |

## 5. Representation notes 36–39

| Note | Change | Equivalence lemma (file:line) | Verdict |
|---|---|---|---|
| 36 | Example 1 with terminal set `univ`; `P[S]` is `withTerminal S`; `R` is `Problem.R` of the system; the remark on `U = [0,1/4]` is not formalised | `Problem.reach_withTerminal` (Terminal/Reached.lean:103): `(P.withTerminal S).reach b = P.reach b`. The remark is marked "not a Lean target" in revision 5 (spec:243) | ok (the quotation in the note: M6-1) |
| 37 | `q : ℕ → ℝ` with the extra value `q 0 = 0`; `q_∞` is a supremum | `q_one` (Terminal/Example1.lean:67): `q 1 = 1/4`, and `q_succ` (:65): `q (n+1) = 1/4 + √√(q n)`. Together they fix `q_N` for `N ≥ 1` by induction. The value `q 0` occurs in no statement except `q_strictMono`, which it strengthens (M6-2), and `qInf`, whose characterisation does not depend on it. `q_tendsto` is the equivalence lemma for `q_∞`: the supremum is the unique positive solution | ok |
| 38 | (b): "CL(ℝ) holds with κ_f ≡ 0" is `CL univ` plus `TerminalLaw (fun _ => 0) univ` for `P[ℝ]`; "the unique u with J = V" is existence plus uniqueness, in `EReal` | none needed: the literal reading. The D3 remark `cl_iff_exists_terminalLaw` links `CL` and terminal laws | ok |
| 39 | (c): `N = M + 1` with `3 ≤ M`; `p_N = pPlan N`; constant sequences given by `∀ k` equations; `u_k⁺ = shiftedPlan` | `neZero_iff_one_le` is not needed here. The horizon `M + 1` is convention C1 (note 2). Function extensionality turns the `∀ k` equations into the constant sequences | ok |

## 6. Fixes for M5-1 to M5-3 of `docs/REVIEW_M5.md`

| Finding | Recommendation | What was done (file:line) | Verdict |
|---|---|---|---|
| M5-1 | add `mem_feasible_succ_of_loop` and `Cycle.mem_reach` to the audit | Audit.lean:172; both appear in the live audit output | **done** |
| M5-2 | fix the value of `M` in note 35; move the C1.4 row | Note 35 (THEOREM_MAP.md:326–332) now reads `M = i + (β_i − 1)` for `β_i < ∞` and `M = i` for `β_i = ∞`, citing `ENat.toNat ⊤ = 0`. The rows C1.2, C1.3 and C1.4 (THEOREM_MAP.md:197–199) are now adjacent | **done** |
| M5-3 | update the module of 1.4(iii) in the spec | Revision 5 places 1.4(iii) in Ladder/Realisation: §2 (spec:66–67), §11 (spec:456–457: separate rows "1.4 except (iii)" in Ladder/Onsets and "1.4(iii)" in Ladder/Realisation), and §13 (spec:521: M5 module "Ladder/Realisation"). THEOREM_MAP records `onset_pair_realised` at Ladder/Realisation.lean:389 (THEOREM_MAP.md:114, 133); `#check` confirms it is unchanged | **done**; the spec and the map now agree. The map's wording still describes the change as pending (M6-1) |
| (§11 of that review) | link the M5 review and update the M5 status | THEOREM_MAP.md:436–443, CLAUDE.md:60 and VALIDATION.md:11 | **done** |

Every finding of the earlier reviews is recorded with its resolution in THEOREM_MAP.md:403–443, as spec §12.7 (spec:495) requires.

### 6.1 Endpoint list and counts

| Source | Endpoints | Supporting | Total |
|---|---|---|---|
| `scripts/Audit.lean`, live run | 85 | 206 | 291 |
| VALIDATION.md:69–75 and :382 | 85 | 206 | 291 |
| THEOREM_MAP endpoint tables | 85 names, identical to `auditEndpoints` | — | — |

**Comparison with spec §11.** The 85 audited endpoints are:
- the 73 §11 names of M1–M6;
- the three declarations for the remarks of 2.3 and 3.2;
- the 9 controls proved so far, now including C3.2.

The §11 names that are not audited are exactly the M7–M8 items, including the new `DualRail.exists_presentation` (spec:475).

**Axiom breakdown.** The live run has 269 declarations with `[propext, Classical.choice, Quot.sound]`, 4 with `[propext, Quot.sound]`, 2 with `[propext]`, and 16 with none. VALIDATION.md:81–86 gives the same numbers.

**Arithmetic.** Since the M5 review:
- +9 endpoints: the 8 `Example1` endpoints and `C3_2`.
- +18 supporting declarations: the 2 lemmas of M5-1, and 16 `Example1` declarations (Audit.lean:180–184: the system, `q`, `qInf`, `pPlan`, and the 12 lemmas cited in THEOREM_MAP).
- That gives 264 + 27 = 291.

**Declarations not in the audit list.** 23 of the 48 new declarations are not listed, for example `q_zero`, `tendsto_q`, `seq` and `adm_zeros`.
- THEOREM_MAP cites none of them, so the principle agreed under M3-1 holds.
- All 23 are clean (§8).

## 7. No gaps (spec §12.2)

Run from the project root:

```
grep -rnwE "sorry|admit|native_decide|implemented_by|unsafe|axiom" LeanMPCTheorems LeanMPCTheorems.lean scripts
grep -rniE "sorry|admit|native|implemented_by|unsafe|axiom" LeanMPCTheorems LeanMPCTheorems.lean
grep -rnE "\bopaque\b|@\[extern|\bextern\b|set_option|\bmacro\b|\belab\b|\bsyntax\b|debug\.|skipKernel|ofReduceBool|trustCompiler|partial def|@\[csimp|run_tac" LeanMPCTheorems LeanMPCTheorems.lean scripts
```

**Results.**
- The first search matches only the doc comment and message strings of `scripts/Audit.lean` (lines 7, 197, 198). None of these is a declaration.
- The second and third searches find nothing.
- `Terminal/Example1.lean` and the new C3.2 block use no `decide`, declare no instance, and have no decidability binder. The word "classical" occurs there only as the theorem name `Example1.classical`.

## 8. Axioms (spec §12.3) and M1–M5 regression

**Project audit.**
- `lake env lean scripts/Audit.lean` exits with code 0 and ends with `axiom audit passed: 85 endpoints and 206 supporting declarations use only propext, Classical.choice, Quot.sound`.
- All 291 `ok` lines and the final line are identical to the output recorded in VALIDATION.md:91–382.

**M1–M5 regression.** The four earlier scratch files were run again:
- M1–M2: 56 `#print axioms`, 40 `#check`;
- M3: 66, 19, 16;
- M4: 103, 24, 17;
- M5: 27, 12, 13.

All four outputs are byte-identical to the earlier runs. So none of the M1–M5 statements checked before has changed, and neither have their axioms or the printed definitions.

**Independent `#print axioms`.** These are the 48 declarations added since the M5 review: the 47 of `Terminal/Example1.lean` and `Controls.C3_2`. All use exactly the three permitted axioms.

```
'MPC.Example1.problem' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.mem_Z' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.f_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.ℓ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.Vf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.Xf_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.q' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.q_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.q_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.q_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.q_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.q_lt_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.q_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.q_bdd' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.qInf' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.q_le_qInf' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.q_lt_qInf' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.qInf_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.tendsto_q' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.qInf_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.fourth_root_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.root_aux' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.fixed_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.reach_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.fourth_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.exists_input_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.mem_feasible_iff_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.feasible_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.q_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.q_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.iUnion_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.classical' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.cost_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.zero_mem_admSet_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.zero_unique_optimal' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.pPlan' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.seq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.seq_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.seq_succ_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.seq_end' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.pPlan_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.adm_succ_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.adm_zeros' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.adm_seq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.adm_seq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.shiftedPlan_pPlan' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Example1.closedLoop' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C3_2' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 9. Build (spec §12.1)

- `lake build`: `Build completed successfully (4176 jobs)`. The job count grew because of the new Mathlib imports for square roots and monotone convergence. The build was already up to date, and no warning was replayed.
- Fresh elaboration of each source file with `lake env lean <file>`: exit code 0 and no messages for all 14 files:
  - the 13 modules under `LeanMPCTheorems/`, including the new `Terminal/Example1.lean`;
  - `LeanMPCTheorems.lean`.
- The reviewer did not delete build outputs, so no clean rebuild was made. VALIDATION.md:32–52 records the Prover's clean rebuild.

## 10. File/line entries of THEOREM_MAP

- **Tables.** A script compared every file/line entry with the declaration lines in the sources: 292 entries in the endpoint, definition and auxiliary-lemma tables, including the line numbers in parentheses.
  - All entries are correct.
  - Eight names the script flagged are notation in text columns, not declarations: `U`, `N`, `s` (line 68), `P_g` (91), `z` (118), and `v_d`, `w`, `r` (200). The declarations on those rows matched.
- **Controls.lean.** An import line was added to `Controls.lean`, so its declarations moved down by one line. Every Controls entry was checked by grep against the new lines:
  - C3_1 27, C4_1 162, C4_2 195, C1_1 219, C1_2 278, C1_3 344, C1_4 384, C2_1 395, C3_2 419;
  - ER 71 (64) and ER2 182 (177);
  - C12/C13/C14 `problem`, `edges`, `E` at 263/253/257, 313/303/307 and 370/360/364.

  All are correct.
- **Prose references.** The references in notes 1–39 were checked, including Example1.lean:67 and :65 in note 37. All are correct.

## 11. Requested actions

The task instructions said not to edit existing files, so the actions below are left to the owners named.

| Owner | Action | Finding |
|---|---|---|
| Prover | Cite spec revision 5 in THEOREM_MAP.md (:3, :9), VALIDATION.md (:4, :71, :389, :406), CLAUDE.md (:45, :50), README.md (:48) and Controls.lean:13. | M6-1 |
| Prover | Reword THEOREM_MAP.md:133, note 34 (:320–325) and the M5-3 resolution (:442–443): revision 5 now places 1.4(iii) in Ladder/Realisation. Update the quotation in note 36 (:337–338), and add "presentations of D5.3" to the M7 row of CLAUDE.md (:62). | M6-1 |
| Prover | Change the note at THEOREM_MAP.md:141 to "stronger (also `q_0 < q_1`; note 37)". | M6-2 |
| Prover | Link this file from THEOREM_MAP's reviewer record (line 445, "M6: awaiting review"), and update the M6 status at THEOREM_MAP.md:18, VALIDATION.md:11 and CLAUDE.md:61. | — |
