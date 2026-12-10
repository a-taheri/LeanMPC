# Review of milestones M1 and M2

Reviewer report (spec §13, role *Reviewer*), 2026-12-09.

**Scope.** This review covers:
- the 39 endpoints that `docs/THEOREM_MAP.md` lists for M1 and M2;
- the definitions those endpoints rest on;
- every representation change, together with its equivalence lemma.

**Reference.** `MPC_Six_Theorems_Lean_Spec.md` as it is on disk now. Its header reads "Version 2026-12-09" and the file was last modified on 2026-12-09 at 10:39 (see R-1). "spec:N" below means line N of that file. Lean file paths are relative to `LeanMPCTheorems/`.

**Environment.** Lean 4.36.0 (commit `611c117`). Mathlib at tag `v4.36.0`, as pinned in `lake-manifest.json`.

**Constraints.** The reviewer changed no existing file. The Lean checks that needed new commands (`#print axioms`, `#check`, `#print`) ran from a scratch file outside the repository, which contains no proofs.

---

## 1. Verdict

| Check | Result |
|---|---|
| Statements (quantifiers, hypotheses, conclusions) | **All 39 endpoints match the spec.** No hypothesis is added or missing, and no quantifier is changed. |
| Representation changes | All 18 notes of THEOREM_MAP were checked. Every change has a proved equivalence lemma or needs none, with one partial exception: the index guard inside `Rep` (R-2). |
| No gaps (spec §12.2) | The sources contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `unsafe`, and no other escape hatch (§6). |
| Axioms (spec §12.3) | `#print axioms` ran on 56 declarations: the 39 endpoints, the D3 remark and the two counterexamples, and 14 equivalence lemmas. Only `propext`, `Classical.choice` and `Quot.sound` occur. `scripts/Audit.lean` passes (110 declarations). |
| Build (spec §12.1) | `lake build` succeeds. Each of the 8 source files re-elaborates with no error and no warning. |
| THEOREM_MAP file/line entries | All correct. |
| Docstrings and names | Every endpoint has a docstring with its item number. Every name is the spec §11 default, in the namespace that §11 gives. |

**M1 and M2 pass review.** No finding changes the truth or the statement of an endpoint. Six findings concern the documentation, the audit list and the controls.

## 2. Findings

| # | Severity | Summary |
|---|---|---|
| R-1 | Documentation; fix before the next milestone | D-1 and D-2 are still recorded as deviations, but the current spec already contains `Nonempty (X → U)`. |
| R-2 | Minor (rule 4 / spec §13 rule 3) | `Rep` has no equivalence lemma for its index guard. |
| R-3 | Minor (audit coverage) | Four equivalence lemmas cited in THEOREM_MAP are missing from `scripts/Audit.lean`. |
| R-4 | Wording | The check for `attained_of_wtc_of_finite` says "exact" but does not mention its context hypothesis. |
| R-5 | Open (process) | The controls for D1 and D2 have not been proved yet. |
| R-6 | Nit | One sentence in VALIDATION.md is inaccurate. |

### R-1. D-1 and D-2 are no longer deviations from the spec

- **Spec text now.** spec:162 (Lemma 1.1(5)): "Conversely, suppose WTC_N holds, some map X → U exists (`Nonempty (X → U)`, i.e. U ≠ ∅ or X = ∅), and …". spec:227 (D3): "If some map X → U exists (`Nonempty (X → U)`), this is equivalent to: some κ_f satisfies (4)–(6) on S for P[S]."
- **Lean.** `terminalLaw_of_wtc_of_attained` (Ladder/Rungs.lean:401) and `cl_iff_exists_terminalLaw` (Terminal/Reached.lean:225) carry exactly this hypothesis. Measured against the current spec, both statements are **exact**.
- **Where the docs still call them deviations:**
  - THEOREM_MAP.md:12, 16–25, 55, 177, 189–190;
  - README.md:53;
  - CLAUDE.md:50 and 59–63;
  - VALIDATION.md:68;
  - the docstrings at Ladder/Rungs.lean:19–22 and 398–400, and at Terminal/Reached.lean:16–18 and 223–224 ("Deviation from the spec: the hypothesis … is added").
- **Probable cause.** The spec was last modified at 10:39. That is later than THEOREM_MAP.md (10:16), VALIDATION.md (10:17), README.md (10:17) and CLAUDE.md (10:17). The spec was probably amended after these documents were written. Its header (spec:3) still says "Version 2026-12-09", so THEOREM_MAP.md:3 ("version 2026-12-09") does not tell which text was used.
- **Recommendation.**
  - *Leader:* give the spec a revision marker and a one-line changelog naming the two amendments, and cite that revision in THEOREM_MAP.md:3.
  - *Prover:*
    - In THEOREM_MAP.md, change the check at line 55 to "exact (spec amended)".
    - Rename the section "Deviations from the spec" to "Spec amendments". Keep the two counterexamples there as the reason for the amendments: `terminalLaw_of_wtc_of_attained_needs_maps` (Rungs.lean:442) and `cl_iff_exists_terminalLaw_needs_maps` (Reached.lean:241).
    - Update README.md, CLAUDE.md, VALIDATION.md and the four docstrings. The docstring change touches only comments, but it is still a source edit and needs a rebuild.

### R-2. `Rep` has no equivalence lemma for its index guard

- **Spec.** D2 (spec:193–195): "(∀i, i + 1 < b ⇒ v_i = u_{i+1})".
- **Lean.** `Problem.Rep` (Committed.lean:84; the condition is at :87): `∀ (i : ℕ) (_ : i + 1 < b) (hiN : i + 1 < N), v ⟨i, _⟩ = u ⟨i + 1, hiN⟩`. When `b ≤ N`, the guard `i + 1 < N` adds nothing. That holds at every use: in 2.1, N = b + a; in 2.6, b ∈ {1, N}. The endpoints are therefore correct.
- **Gap.** THEOREM_MAP note 13 (THEOREM_MAP.md:145–148) cites `mem_warmClass_iff_of_le` (Committed.lean:109) as the equivalence lemma. That lemma covers `warmClass`, and through it `warmValue` and `IsWarmSeq`. It does not cover `Rep`, which repeats the guard in its own body.
  - The equivalence for `Rep` can only be pieced together from three lemmas: `rep_iff_warmValue_le` (Committed.lean:115), `mem_warmClass_iff_of_le`, and `biInf_le_coe_iff` (Rungs.lean:58).
  - No single declaration states it, but rule 4 of CLAUDE.md asks for a proved equivalence lemma.
- **Recommendation (Prover).**
  - Add a lemma such as `Problem.rep_iff_of_le (hbN : b ≤ N) : P.Rep N b ↔ …`, whose right-hand side is the text of D2 with `∀ i (hib : i + 1 < b)` and no `i + 1 < N` guard.
  - Cite it in note 13 and add it to `auditSupport`.

### R-3. Four equivalence lemmas are missing from the audit list

- **Missing lemmas.** THEOREM_MAP cites four equivalence lemmas that are not in `auditSupport` (scripts/Audit.lean:55–91):

  | Lemma | Location | Cited in |
  |---|---|---|
  | `prefixState_zero` | Problem.lean:101 | note 4 (THEOREM_MAP.md:120–123) |
  | `prefixState_succ_of_lt` | Problem.lean:105 | note 4 (THEOREM_MAP.md:120–123) |
  | `mem_feasible_iff` | Problem.lean:143 | note 6 (THEOREM_MAP.md:126–127) |
  | `feasibilityOnly_eq_self` | Properties.lean:88 | note 8 (THEOREM_MAP.md:130–131) |

- **Reviewer check.** `#print axioms` on all four gives `[propext, Classical.choice, Quot.sound]` (§7). Nothing is wrong with the lemmas; the audit list is simply incomplete. The endpoints themselves are fully covered, because `collectAxioms` follows every dependency of a declaration. This finding only affects equivalence lemmas that no endpoint uses.
- **Recommendation.** Add the four lemmas, and the lemma from R-2 once it exists, to `auditSupport`. Then update the count in VALIDATION.md.

### R-4. The check for `attained_of_wtc_of_finite` omits its context hypothesis

- **Statements.** spec:162 says "(in particular, when U is finite and nonempty)". Lean (Rungs.lean:428): `[Finite U] (N : ℕ) (hW : P.WTC N) : ∀ y ∈ P.Xf ∩ P.reach N, InfAttained {…}`.
- **Assessment.** The Lean statement adds `WTC_N` and drops "nonempty". Both choices are correct:
  - The parenthetical sits inside "suppose WTC_N holds", and without `WTC_N` it is false. If no `v` satisfies `(y,v) ∈ Z ∧ f(y,v) ∈ X_f`, the set is empty. Its infimum is then ⊤, which is not attained.
  - Given `WTC_N`, every `y ∈ X_f ∩ R_N` already has such a `v`. So "U nonempty" adds nothing to attainment.
- **Recommendation.**
  - Reword THEOREM_MAP.md:56 from "exact" to "exact, read in the context of the converse (WTC_N assumed); 'nonempty' is implied".
  - Optional: add a corollary `[Finite U] [Nonempty U] → WTC_N → ∃ κ_f, …` that combines this lemma with `terminalLaw_of_wtc_of_attained`; a nonempty `U` gives `Nonempty (X → U)`. That corollary would formalise the whole parenthetical.

### R-5. The controls for D1 and D2 have not been proved yet

- **Pending controls.**
  - C2.1 (spec:421) is the only control on `Rep` and `warmClass`. It needs E1, which belongs to Theorem 1.5 (M4).
  - C1.1–C1.4 (spec:417–420) are the controls on `trueRungs`, `profile`, `onsetS` and `onsetT`. They are also pending.
  - The only proved control is C3.1 (Controls.lean:21).
- **D1.2–D1.3 are checked by reading only.** The definitions `IsAdmissibleProfile`, `ofProfile`, `profileOf`, `profile`, `onsetS` and `onsetT` (Rungs.lean:115–123, 188–198) are not used by any proved M1–M2 statement, apart from the ρ lemmas. The reviewer checked them by reading: they match spec:147–153 (§4). Nothing yet guards them against vacuity.
- **D2 is partly guarded already.** `rep_one_iff`, `rep_full_iff` and `committed_converse` tie `Rep`, `W_b` and `B_b` to `S_N`, `WTC_N` and `¬Λ`.
- **Decision needed (Leader).** Spec §13 (spec:492) says the Leader merges a module only when its controls pass. The Leader can either record the deferral of C1.x and C2.1 as accepted for M2 (the milestone plan puts all controls under M9), or define E1 earlier.

### R-6. One sentence in VALIDATION.md is inaccurate

VALIDATION.md:71 says "six ℕ-valued definitions of D1 use no axiom". The six declarations are:
- `Omega`, `IsUpSet`, `principalUpSet`, `IsAdmissibleProfile`, `ofProfile`: sets of, or predicates on, ℕ × ℕ and ℕ → ℕ∞;
- `rhoOf`: a map with values in `WithTop ℤ`.

None of them is ℕ-valued. Suggested wording: "six D1 definitions use no axiom".

---

## 3. Endpoints: Lean statement against the spec

**Method.** Each endpoint's elaborated type (`#check @name`) was compared with the spec text.
- "Exact" means the same quantifiers, the same hypotheses and the same conclusion.
- Encodings are explained in §5.
- Every item was also checked for degenerate cases: N = 0, and empty X, U or S. Only the two cases of R-1 (now in the spec) and the context of R-4 need an extra hypothesis. Every other item is proved as stated, so it holds in all degenerate cases.

### M1

| Item (spec line) | Declaration | File:line | Verdict | Remarks |
|---|---|---|---|---|
| D0.2 explicit form, admissibility (103–104) | `Problem.adm_iff_explicit` | Basic/Problem.lean:175 | exact | `∀ i < N` is `∀ i : Fin N`; `s_i` is `prefixState x u i` (notes 3, 4) |
| D0.2 explicit form, cost (105) | `Problem.cost_eq_explicit` | Basic/Problem.lean:187 | exact | `Σ_{i<N}` is `∑ i : Fin N` |
| Lemma 0(a), admissibility (130, 133) | `Problem.adm_append_iff` | Basic/Lemma0.lean:124 | exact | `Pre_k` (Lemma0.lean:42) uses the prefix states of `p` |
| Lemma 0(a), cost (131, 133) | `Problem.cost_append` | Basic/Lemma0.lean:137 | exact | "in that case" is kept as the hypothesis `Adm_{k+m}`; the unconditional form is `cost_append_eq` |
| Lemma 0(b) (134) | `Problem.value_succ` | Basic/Lemma0.lean:207 | exact | infimum over the `u` with `(x,u) ∈ Z`, taken in `EReal` |
| Lemma 0(c), `R_{b+1} ⊆ R_b` (135) | `Problem.reach_succ_subset` | Basic/Lemma0.lean:231 | exact | |
| Lemma 0(c), characterisation (135) | `Problem.mem_reach_iff` | Basic/Lemma0.lean:239 | exact | |

### M2: Lemma 1.1 (Ladder/Rungs.lean)

| Item (spec line) | Declaration | Line | Verdict | Remarks |
|---|---|---|---|---|
| (1) (156) | `rung_succ_right` | 272 | exact | |
| (2) (157) | `rung_shift` | 276 | exact | |
| (3) (158) | `trueRungs_isUpSet` | 294 | exact | an up-set includes `S ⊆ Ω`, as D1.1 defines it (note 9) |
| (4), `(N−1,N) ∈ 𝒯 ⇔ S_N` (159) | `rung_iff_shiftProp` | 336 | exact | `N ≥ 1` is `[NeZero N]` (note 1) |
| (4), `(0,N) ∈ 𝒯 ⇔ WTC_N` (160) | `rung_zero_iff_wtc` | 371 | exact | for every `N ∈ ℕ` |
| (4), `(N,N) ∈ 𝒯 ⇔ ∀x, V_{N+1} ≤ V_N` (161) | `rung_diag_iff` | 379 | exact | |
| (5), first part (162) | `wtc_of_terminalLaw` | 387 | exact | |
| (5), converse (162) | `terminalLaw_of_wtc_of_attained` | 401 | **exact against the current spec** | `Nonempty (X → U)` is now in spec:162 (R-1). The attainment set is written inline; it equals `Γ_{X_f}(y)` |
| (5), "in particular, when U is finite" (162) | `attained_of_wtc_of_finite` | 428 | exact in context | see R-4 |

### M2: Theorem 2 (Committed.lean)

| Item (spec line) | Declaration | Line | Verdict | Remarks |
|---|---|---|---|---|
| 2.1 (204) | `committed_iff` | 205 | exact | horizon `b + a`; `b ≥ 1` is `[NeZero b]` (note 12); index guard: R-2 |
| 2.2, descent and sum bound (205–208) | `warm_descent` | 223 | exact | all three bounds, for all `k` and `K`; `ε_k > 0` is part of `IsWarmSeq` (note 14) |
| 2.2, summability and convergence (210–212) | `warm_summable` | 257 | exact | `ℓ ≥ 0` is `∀ y v`; `V_f ≥ 0` is `∀ y`; `σ ≥ 0`, and `σ ≤ ℓ` on `Z` |
| 2.3 (213) | `warm_exists` | 305 | exact | `V_{a+1}(s) > −∞` is `⊥ < value (a+1) s` for `s ∈ R_b`; the sequence starts at `(x₀, p₀)` |
| 2.3, remark (213) | `value_bot_lt_of_nonneg`, `value_bot_lt_of_finite` | 325, 331 | stronger | both prove `V_N(s) > −∞` for every `N` and `s`; `[Finite U]` is the spec's own condition |
| 2.4 (214) | `committed_converse` | 344 | exact | |
| 2.5, `W_b ⊆ W_{b′}` and `B_{b′} ≤ B_b` (216) | `warmClass_antitone`, `warmValue_mono` | 385, 393 | exact | `1 ≤ b′ ≤ b ≤ N` are three hypotheses. `NeZero N` is built inside the statement, so there is no extra binder (confirmed by `#check`) |
| 2.5, `Λ(N−b,b) ⇒ Λ(N−b′,b′)` (217) | `rung_committed_mono` | 400 | exact | the unused hypothesis `1 ≤ b′` is kept as `_hb'` |
| 2.6 (218) | `rep_one_iff`, `rep_full_iff` | 409, 419 | exact | `[NeZero N]` |

### M2: Theorems 3.1–3.5 and control C3.1

| Item (spec line) | Declaration | File:line | Verdict | Remarks |
|---|---|---|---|---|
| 3.1 (231) | `reachedTerminal_eq` | Terminal/Reached.lean:169 | exact | `1 ≤ N`; covers both pairs, `P[S]`/`P[S∩R_N]` and `P[S]`/`P[S∩R]`; costs are equal for every plan |
| 3.2 (232) | `cl_imp_wtc`, `wtc_iff_inter_reach`, `wtc_iff_cl_inter_reach` | Terminal/Reached.lean:185, 191, 196 | exact | the attainment hypothesis is guarded by `Γ_S(y) ≠ ∅`, as in the spec |
| 3.2, "in particular when U is finite" (232) | `gamma_attained_of_finite` | Terminal/Reached.lean:215 | exact | |
| 3.3 (233) | `wtcFamily_sUnion`, `clFamily_sUnion`, `largest_terminal_mono` | Terminal/Reached.lean:248, 259, 270 | exact | every clause is present; `1 ≤ N` is kept although the proof does not use it |
| 3.4 (234) | `noGain_of_attained` | Terminal/Reached.lean:285 | exact | the hypothesis has no `Γ ≠ ∅` guard, as in the spec |
| 3.5 (235–237) | `gapExample` | Terminal/Reached.lean:321 | exact | `X = Fin 1`. The base terminal set `Set.univ` plays no role: `Gamma`, `WTCSet`, `CL`, `R` and `withTerminal` do not read `P.Xf` (checked) |
| C3.1 (422) | `Controls.C3_1` | Controls.lean:21 | exact | |

## 4. Definitions

| Spec (line) | Declaration(s) | File:line | Verdict |
|---|---|---|---|
| D0.1 (89–95) | `Problem` | Basic/Problem.lean:30 | matches: the same five fields with the same types |
| D0.2 (97–101) | `finalState`, `Adm`, `cost`, `admSet`, `value`, `feasible` | Basic/Problem.lean:49, 55, 60, 65, 69, 73 | match: the same recursion on `N`; `value` is `⨅` in `EReal`; `X_N` is literally `A_N(x) ≠ ∅` |
| D0.2, prefix states (103) | `prefixState` | Basic/Problem.lean:92 | matches on `i ≤ N` (note 4) |
| D0.3 (107) | `reach`, `R` | Basic/Problem.lean:79, 84 | match |
| Lemma 0(a), `Pre_k` and `C_k` (133) | `Pre`, `prefixCost` | Basic/Lemma0.lean:42, 46 | match |
| D0.4 (109–112) | `TerminalLawAt`, `TerminalLaw` | Basic/Properties.lean:39, 44 | match: (4), (5) and (6) |
| D0.5 (114) | `ShiftProp` | Basic/Properties.lean:52 | matches |
| D0.6 (116) | `WTC` | Basic/Properties.lean:62 | matches |
| D0.7 (119–120) | `IsFeasibilityOnly`, `feasibilityOnly`, `StrongFeasible`, `Digraph.problem` | Basic/Properties.lean:69, 74, 82, 199 | match. The digraph problem takes `[Fintype V]` ("a finite type V"); `E : V → V → Prop` carries no decidability assumption |
| D0.8 (122–126) | `shiftedPlan`, `IsClosedLoop` | Basic/Properties.lean:130, 136 | match; horizon `M + 1` (convention C1) |
| D1.1 (142–145) | `Rung`, `Omega`, `trueRungs`, `IsUpSet`, `principalUpSet` | Ladder/Rungs.lean:180, 97, 184, 101, 105 | match. The order on ℕ × ℕ is Mathlib's componentwise order on `Prod` |
| D1.2 (148–151) | `profile`, `IsAdmissibleProfile`, `ofProfile`, `profileOf`, `rhoOf` | Ladder/Rungs.lean:188, 115, 119, 123, 128 | match. Subtraction in `ℕ∞` is truncated, as the spec says; the truncation of `N − a` in ℕ only matters outside Ω |
| D1.3 (153) | `onsetS`, `onsetT` | Ladder/Rungs.lean:193, 197 | match. `onsetS` binds `NeZero N` and passes that hypothesis to `ShiftProp` (checked with `pp.explicit`) |
| "attained" (162, 225) | `InfAttained` | Ladder/Rungs.lean:73 | matches D3: the infimum, taken in `EReal`, belongs to the set |
| D2 (193–199) | `Rep`, `warmClass`, `warmValue`, `IsWarmSeq` | Committed.lean:84, 91, 96, 102 | match, with two encodings: the index guard (note 13, R-2), and `ε_k > 0` as the first conjunct of `IsWarmSeq` (note 14) |
| D3 (224–228) | `withTerminal`, `Gamma`, `WTCSet`, `CL`, `wtcFamily`, `clFamily`, `wStar`, `cStar` | Terminal/Reached.lean:32, 40, 44, 48, 52, 56, 60, 64 | match |
| D3, remark (227) | `cl_iff_exists_terminalLaw` | Terminal/Reached.lean:225 | exact against the current spec (R-1) |

## 5. Representation changes and equivalence lemmas (THEOREM_MAP notes 1–18)

| Note | Change | Equivalence lemma (file:line) | Verdict |
|---|---|---|---|
| 1 | `N ≥ 1` is `[NeZero N]`, and `b ≥ 1` is `[NeZero b]` | `neZero_iff_one_le` (Basic/Properties.lean:28) | proved; axioms `[propext]` |
| 2 | `N ≥ 1` is the horizon `M + 1` in D0.8 | none needed: convention C1 allows it (spec:32) | ok |
| 3 | `∀ i < N` and `Σ_{i<N}` range over `Fin N` | Mathlib's `Fin.forall_iff` and `Fin.sum_univ_eq_sum_range` | ok |
| 4 | prefix states are indexed by ℕ | `prefixState_zero`, `prefixState_succ_of_lt`, `finalState_eq_prefixState` (Basic/Problem.lean:101, 105, 134) | proved. These equations determine `s_0, …, s_N` uniquely. The first two are missing from the audit list (R-3) |
| 5 | `cost_append` keeps the hypothesis "in that case" | `cost_append_eq` (Basic/Lemma0.lean:130) | proved |
| 6 | `X_N` is written literally | `mem_feasible_iff` (Basic/Problem.lean:143) | proved; missing from the audit list (R-3) |
| 7 | the digraph problem takes `[Fintype V]`; "its plans are walks" | `Digraph.adm_iff_walk` (Basic/Properties.lean:223) | proved |
| 8 | feasibility-only is both a predicate and a construction | `feasibilityOnly_eq_self` (Basic/Properties.lean:88) | proved; missing from the audit list (R-3) |
| 9 | an up-set includes `S ⊆ Ω` | none needed: this is the literal reading of D1.1 | ok |
| 10 | "attained" is `InfAttained` | `infAttained_iff` (Ladder/Rungs.lean:77) | proved |
| 11 | ρ takes values in `WithTop ℤ` | `rhoOf_eq_neg_one_iff`, `rhoOf_add_one`, `rhoOf_injective` (Ladder/Rungs.lean:132, 145, 156) | proved |
| 12 | the D2 horizon is `b + a` | none needed: D2 allows it (spec:192) | ok |
| 13 | index guard `i + 1 < N` | `mem_warmClass_iff_of_le` (Committed.lean:109) covers `W_b`; there is none for `Rep` | **partial** (R-2) |
| 14 | `ε_k > 0` is part of `IsWarmSeq` | none needed: the spec defines the notion only for such ε | ok |
| 15 | `Rep` expressed through `W` and `B` | `rep_iff_warmValue_le` (Committed.lean:115) | proved (an auxiliary lemma, not a representation change) |
| 16 | in 2.5, `NeZero N` is built from the hypotheses | none | ok; confirmed in the elaborated type |
| 17 | D3 notions are stated for `P.withTerminal S`; `WTC(S)` is named `WTCSet`; `{0}` is `Fin 1` | none | ok. Names of definitions are free (spec §13, rule 1) |
| 18 | multi-part items are split into several declarations or joined into one conjunction | none | ok; every part is present (§3) |

## 6. No gaps (spec §12.2)

Run from the project root:

```
grep -rnwE "sorry|admit|native_decide|implemented_by|unsafe|axiom" LeanMPCTheorems LeanMPCTheorems.lean scripts
grep -rniE "sorry|admit|native|implemented_by|unsafe|axiom" LeanMPCTheorems LeanMPCTheorems.lean scripts
grep -rnE "\bopaque\b|@\[extern|\bextern\b|set_option|\bmacro\b|\belab\b|\bsyntax\b|debug\.|skipKernel|ofReduceBool|trustCompiler|partial def|@\[csimp|run_tac|\bdecide\b" LeanMPCTheorems LeanMPCTheorems.lean scripts
```

**Results.**
- The first two searches match only in `scripts/Audit.lean`: in the doc comment (lines 4–8), in the call to `collectAxioms` (line 97), and in message strings (lines 102–105). None of these matches is a declaration.
- The third search finds nothing.
- No endpoint carries a `Decidable` instance. `[Finite U]` occurs only in the three declarations for the spec's "U finite" remarks (Rungs.lean:428, Committed.lean:331, Reached.lean:215). `[Fintype V]` occurs only in D0.7.

## 7. Axioms (spec §12.3)

**Project audit.** `lake env lean scripts/Audit.lean` exits with code 0. Its last line reads: `axiom audit passed: 39 endpoints and 71 supporting declarations use only propext, Classical.choice, Quot.sound`.

**Independent `#print axioms`.**
- The scratch file contains `import LeanMPCTheorems`, one `#print axioms` command for each of the 56 declarations below, and `#check @…` for the endpoints.
- It was run with `lake env lean <scratch file>` from the project root; exit code 0.
- To reproduce: put the same commands in any file outside the library and run it the same way.

```
'MPC.Problem.adm_iff_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.cost_eq_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.adm_append_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.cost_append' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.value_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.reach_succ_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.mem_reach_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.rung_succ_right' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.rung_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.trueRungs_isUpSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.rung_iff_shiftProp' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.rung_zero_iff_wtc' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.rung_diag_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.wtc_of_terminalLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.terminalLaw_of_wtc_of_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.attained_of_wtc_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.committed_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.warm_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.warm_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.warm_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.value_bot_lt_of_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.value_bot_lt_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.committed_converse' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.warmClass_antitone' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.warmValue_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.rung_committed_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.rep_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.rep_full_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.reachedTerminal_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.cl_imp_wtc' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.wtc_iff_inter_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.wtc_iff_cl_inter_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.gamma_attained_of_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.wtcFamily_sUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.clFamily_sUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.largest_terminal_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.noGain_of_attained' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.gapExample' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C3_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.cl_iff_exists_terminalLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.terminalLaw_of_wtc_of_attained_needs_maps' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.cl_iff_exists_terminalLaw_needs_maps' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.neZero_iff_one_le' depends on axioms: [propext]
'MPC.Problem.prefixState_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.prefixState_succ_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.finalState_eq_prefixState' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.cost_append_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.mem_feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.adm_iff_walk' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.feasibilityOnly_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.infAttained_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.rhoOf_eq_neg_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.rhoOf_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.rhoOf_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.mem_warmClass_iff_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.rep_iff_warmValue_le' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 8. Build (spec §12.1)

- `lake build`: `Build completed successfully (3180 jobs)`. The build was already up to date, and no warning was replayed.
- Fresh elaboration of each source file with `lake env lean <file>`: exit code 0 and no messages (no error, no warning, no `declaration uses 'sorry'`) for all 8 files:
  - `Basic/Problem.lean`, `Basic/Lemma0.lean`, `Basic/Properties.lean`;
  - `Ladder/Rungs.lean`, `Committed.lean`, `Terminal/Reached.lean`, `Controls.lean`;
  - `LeanMPCTheorems.lean`.
- The reviewer did not delete build outputs, so no clean rebuild was made. VALIDATION.md:32–46 records the Prover's clean rebuild.

## 9. File/line entries of THEOREM_MAP

- A script compared every file/line entry in the endpoint, deviation and definition tables of THEOREM_MAP.md (61 rows) with the declaration lines in the sources.
- The `File.lean:line` references in notes 1–18 and in the auxiliary-lemma table were checked partly by script and partly by hand.
- **All are correct.**

## 10. Requested actions

The task instructions said not to edit existing files. So the actions below are left to the owners named, and THEOREM_MAP.md's "Reviewer record" (lines 179–203) should get a pointer to this file.

| Owner | Action | Finding |
|---|---|---|
| Leader | Give the spec a revision marker and a changelog. Accept the reclassification of D-1 and D-2 as spec amendments. | R-1 |
| Leader | Decide whether controls C1.1–C1.4 and C2.1 stay deferred for M2. | R-5 |
| Prover | Update THEOREM_MAP.md, README.md, CLAUDE.md, VALIDATION.md and the four docstrings named in R-1. | R-1 |
| Prover | Add an equivalence lemma for `Rep` and cite it in note 13. | R-2 |
| Prover | Add the missing equivalence lemmas to `auditSupport`. | R-3 |
| Prover | Fix the two wordings. | R-4, R-6 |
| Prover | After R-1 to R-3: rebuild, re-run the audit, and update VALIDATION.md (number of declarations audited). | — |
