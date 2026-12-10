# Review of milestone M4

Reviewer report (spec §13, role *Reviewer*), 2026-12-09.

**Scope.** This review covers:
- the 19 M4 entries of `docs/THEOREM_MAP.md`: Theorem 1.1, Theorem 1.4 except (iii), Theorem 1.5, and controls C1.1–C1.4 and C2.1;
- the definitions those entries rest on, including the D1.2–D1.3 definitions that M2 introduced but no theorem used until now;
- whether each control states every fact in its row of spec §10, and whether E1 and the three control digraphs are exactly the systems the spec describes;
- representation notes 28–31 and their equivalence lemmas;
- the fixes for M3-1 to M3-5 of `docs/REVIEW_M3.md`, and whether Audit.lean, THEOREM_MAP and VALIDATION agree on the endpoint list and the counts;
- gaps, axioms, build, THEOREM_MAP file/line entries, and a re-run of the earlier scratch files.

**Reference.** `MPC_Six_Theorems_Lean_Spec.md`, "Version 2026-12-09, revision 4" (spec:3, changelog at spec:4–6). The reviewer re-read the whole spec before starting. "spec:N" means line N of that file. Lean file paths are relative to `LeanMPCTheorems/`.

**Environment.** Lean 4.36.0 (commit `611c117`). Mathlib at tag `v4.36.0`, as pinned in `lake-manifest.json`.

**Constraints.** The reviewer changed no existing file. Every Lean check ran from a scratch file outside the repository that contains only `#print`, `#print axioms`, `#check` and `#synth` commands.

---

## 1. Verdict

| Check | Result |
|---|---|
| M4 statements | **All 19 entries match spec revision 4** (§3). |
| Controls against §10 | Each of C1.1–C1.4 and C2.1 states every fact of its row, and nothing else. E1 and the digraphs of C1.2–C1.4 are exactly the systems of spec:186 and spec:422–424, checked with `#print` (§3.2). |
| Definitions | All match the spec. The D1.2–D1.3 definitions are now used by proved statements and by the controls, so they are guarded against vacuity (§4). |
| Representation notes 28–31 | Each one has a proved equivalence lemma or needs none (§5). |
| Fixes M3-1 to M3-5 | All were applied as recommended (§6). |
| Endpoint list and counts | Audit.lean, THEOREM_MAP and VALIDATION agree: 73 endpoints and 169 supporting declarations, 242 in all (§6.1). |
| M1–M3 unchanged | Both earlier scratch files were run again, and their outputs are byte-identical to the earlier runs (§8). |
| No gaps (spec §12.2) | None found. `decide` is used only on computable `Finset` computations, which spec:417 permits (§7). |
| Axioms (spec §12.3) | `#print axioms` ran on all 103 declarations added since the M3 review. 93 use `[propext, Classical.choice, Quot.sound]`, 7 use `[propext, Quot.sound]`, and 3 use none. The audit passes, and its output matches VALIDATION.md line for line (§8). |
| Build (spec §12.1) | `lake build` succeeds. All 12 source files re-elaborate with no error and no warning (§9). |
| THEOREM_MAP file/line entries | All correct (§10). |

**M4 passes review.** There are two findings, both nits about documentation. Neither affects a statement or a proof.

## 2. Findings

| # | Severity | Summary |
|---|---|---|
| M4-1 | Nit (documentation) | THEOREM_MAP note 18 (multi-part items) does not list the multi-part items of M4. |
| M4-2 | Nit (Leader's file) | Three details in CLAUDE.md are out of date or out of order. |

### M4-1. THEOREM_MAP note 18 does not list M4's multi-part items

- **What note 18 says.** Note 18 (THEOREM_MAP.md:229–231) lists the multi-part items, each either stated as one conjunction or split into several declarations. It stops at 4.4.
- **What M4 adds.**
  - Conjunctions: 1.1(ii) and 1.1(iii) (`ofProfile_profileOf`, `profileOf_ofProfile`), 1.5(ii) and 1.5(iii) (`E1.no_terminalLaw`, `E1.feasibleSets`).
  - Split items: 1.1(i) (two declarations), 1.4(i) (two), 1.4(ii) (two), and 1.5(i) (`E1.trueRungs`, `E1.onsets`).
- **Current record.** The M4 table marks only 1.1(ii) and 1.1(iii) as "(conjunction)" (THEOREM_MAP.md:108–109).
- **Recommendation (Prover).** Add these items to note 18.

### M4-2. Three details in CLAUDE.md are out of date or out of order

- **CLAUDE.md:50.** The heading reads "Milestones (spec §13, revision 3)", but the spec is now revision 4. The milestone table itself did not change between revisions 3 and 4.
- **CLAUDE.md:58.** The M3 status is "done (2026-12-09)" with no link to `docs/REVIEW_M3.md`. The M2 row (CLAUDE.md:57) and THEOREM_MAP.md:15 do have the link.
- **CLAUDE.md:35, 38, 42.** The hard rules are numbered 9, 11, 10: rule 11 ("Review") was inserted before rule 10.
- **Recommendation (Leader).** Update the heading and the M3 row, and renumber the rules.

---

## 3. M4 entries: Lean statement against spec revision 4

**Method.** Each entry's elaborated type (`#check @name`) was compared with the spec text. "Exact" means the same quantifiers, the same hypotheses and the same conclusion; encodings refer to the notes in §5.

The Lean statements are proved, so they hold in every degenerate case: `N = 0` where it is allowed, empty `X` or `U`, the empty up-set, and `β ≡ ∞`.

### 3.1 Theorems 1.1, 1.4 and 1.5

| Item (spec line) | Declaration | File:line | Verdict | Remarks |
|---|---|---|---|---|
| 1.1(i), `β(P)` admissible (169) | `profile_admissible` | Ladder/Profiles.lean:88 | exact | for every `P` |
| 1.1(i), `𝒯(P) = U_{β(P)}` (169) | `trueRungs_eq_ofProfile` | Ladder/Profiles.lean:98 | exact | |
| 1.1(ii) (170) | `ofProfile_profileOf` | Ladder/Profiles.lean:103 | exact | `∀ S, IsUpSet S → IsAdmissibleProfile (profileOf S) ∧ ofProfile (profileOf S) = S`. An up-set includes `S ⊆ Ω` (note 9) |
| 1.1(iii) (171) | `profileOf_ofProfile` | Ladder/Profiles.lean:129 | exact | `∀ β, IsAdmissibleProfile β → IsUpSet (ofProfile β) ∧ profileOf (ofProfile β) = β` |
| 1.4(i), `N_S ≤ N_T` (181) | `onsetS_le_onsetT` | Ladder/Onsets.lean:145 | exact | for every `P` |
| 1.4(i), `N_S = 1 ⇔ N_T = 1` (181) | `onsetS_eq_one_iff` | Ladder/Onsets.lean:151 | exact | |
| 1.4(ii), `S_N ⇔ N_S ≤ N` (182) | `shiftProp_iff_onsetS_le` | Ladder/Onsets.lean:121 | exact | `N ≥ 1` is `[NeZero N]` (note 28); `N_S ≤ ↑N` in `ℕ∞` |
| 1.4(ii), `WTC_N ⇔ N_T ≤ N` (182) | `wtc_iff_onsetT_le` | Ladder/Onsets.lean:133 | exact | `N ≥ 1` is the hypothesis `1 ≤ N` (note 28) |
| 1.4(iv) (184) | `Digraph.wtc_iff_terminalLaw` | Ladder/Onsets.lean:221 | exact | "finite digraph problem" is `Digraph.problem V E T` with `[Fintype V]` (note 7); `E : V → V → Prop` with no decidability instance; `N ∈ ℕ`. With `pp.explicit`, the only instance argument is `Fintype V` |
| 1.5(i), `𝒯(E1)` (187) | `E1.trueRungs` | Ladder/Onsets.lean:405 | exact | `{p \| p ∈ Omega ∧ 1 ≤ p.1}` is `{ (a,N) ∈ Ω : a ≥ 1 }` (note 29) |
| 1.5(i), onsets (187) | `E1.onsets` | Ladder/Onsets.lean:410 | exact | `N_S = 2 ∧ N_T = ⊤` |
| 1.5(ii) (188) | `E1.no_terminalLaw` | Ladder/Onsets.lean:428 | exact | `∀ N, 1 ≤ N → z ∈ X_f ∩ R_N ∧ ¬∃ κf, (z, κf z) ∈ Z ∧ f z (κf z) ∈ X_f`. Only (4) and (5) of D0.4 (spec:114–115) are excluded, as the spec says; condition (6) is rightly absent |
| 1.5(iii) (189) | `E1.feasibleSets` | Ladder/Onsets.lean:441 | exact | `X_1 = {c}`; `![z] ∈ A_1(c)`; `z ∉ X_1`; `∀ N ≥ 2, X_N = {c, z}` |
| 1.5(iv) (190) | `onsetS_of_unique` | Ladder/Onsets.lean:460 | exact | "exactly one element" is `∃ x₀, ∀ x, x = x₀` (note 30). `N_S ∈ {1, ∞}` is `N_S = 1 ∨ N_S = ⊤`. `X` and `U` are arbitrary types |

**Other checks:**
- 1.4(iii) is not part of M4 (spec:517). THEOREM_MAP.md:114 lists it with "—" for M5.
- Every entry has a docstring with its item number.
- The names are the defaults of spec §11 (spec:452, 455–456, 479).

### 3.2 Controls C1.1–C1.4 and C2.1

| Control (spec line) | Declaration | Facts of §10 → Lean conjuncts | System | Verdict |
|---|---|---|---|---|
| C1.1 (421) | `Controls.C1_1` (Controls.lean:218) | `(0,N) ∉ 𝒯` for every `N` → `∀ N, (0,N) ∉ 𝒯`. `(1,1) ∈ 𝒯`. `β = (∞,0,0,…)` → `β_0 = ⊤ ∧ ∀ a ≥ 1, β_a = 0`. `S_1` false, `S_2` true. `N_S = 2`, `N_T = ⊤`. All seven facts are present | `E1.problem` | exact |
| C1.2 (422) | `Controls.C1_2` (Controls.lean:277) | `R = {0,1,2}` (with `R = Problem.R = R_1`). `R_2 = {0,2}`. `X_1 = {0,2,3}`. `X_2 = {0,1,2}`. `𝒯 = ↑(0,2)`. `β = (2,1,0,0,…)` → `∀ a, β_a = ↑(2 − a)`. `N_S = 2`, `N_T = 2`. All eight facts are present | `C12.problem` = `Digraph.problem (Fin 4) C12.E {0,1}`, edges `{(0,0),(1,2),(2,0),(3,1)}` | exact |
| C1.3 (423) | `Controls.C1_3` (Controls.lean:343) | `𝒯 = ∅`. `N_S = ⊤`, `N_T = ⊤` | `C13.problem` = `Digraph.problem (Fin 2) C13.E {0}`, edges `{(0,1),(1,0)}` | exact |
| C1.4 (424) | `Controls.C1_4` (Controls.lean:383) | `𝒯 = ↑(0,4)`. `β = (4,3,2,1,0,…)` → `∀ a, β_a = ↑(4 − a)`. `N_S = 4`, `N_T = 4` | `C14.problem` = `Digraph.problem (Fin 4) C14.E {3}`, edges `{(0,1),(1,2),(2,3)}` | exact |
| C2.1 (425) | `Controls.C2_1` (Controls.lean:394) | `Rep_1(2)` → `E1.problem.Rep 2 1`. `Rep_2(2)` fails → `¬ E1.problem.Rep 2 2`. `W_2(c,(c,z)) = ∅` → `E1.problem.warmClass 2 2 c ![c, z] = ∅`. Argument order: `Rep N b` is `Rep_b(N)`, as in M2 | `E1.problem` with `N = 2` | exact |

**The systems, checked with `#print`.**
- **E1.**
  - `E1.State` is an inductive type with exactly the two constructors `c` and `z` (Ladder/Onsets.lean:352).
  - `E1.edges = {(c,c), (c,z), (z,c)}` (Onsets.lean:362), and `E1.E x y := (x, y) ∈ edges` (Onsets.lean:366).
  - `E1.problem = Digraph.problem State E {z}` (Onsets.lean:372).
  - With `Digraph.problem` (Basic/Properties.lean:199) printed as `f x u = u`, `Z = {p | E p.1 p.2}`, `ℓ ≡ 0`, `V_f ≡ 0`, `X_f = T`, this is `P({c,z}, E, {z})` of spec:186 and D0.7 (spec:124).
  - `Digraph.problem` does not use its `Fintype` argument, so the choice of instance (Onsets.lean:358) does not affect the problem.
- **Control digraphs.** `{0,1,2,3}` is `Fin 4` and `{0,1}` is `Fin 2` (note 31). The edge `Finset`s and terminal sets printed above are literally those of spec:422–424.

**Hand check of the facts.** The reviewer recomputed the C1.2 facts by hand from the edges and got the same values: `R_1 = {0,1,2}`, `R_2 = {0,2}`, `X_1 = {0,2,3}`, `X_2 = {0,1,2}`. So did the C1.4 rungs: `Λ(a,b) ⇔ a + b ≥ 4`. So did C2.1: `p = (c,z)` is admissible at `c`, and the only warm candidate `(z, q₁)` would need the edge `z → z`.

## 4. Definitions

| Spec (line) | Declaration | File:line | Verdict and use in M4 |
|---|---|---|---|
| β_a(P) (152) | `Problem.profile` | Ladder/Rungs.lean:188 | matches (`⨅ b, ⨅ (_ : Λ(a,b)), ↑b`). Now used by 1.1(i), `profile_le_iff`, and the values in C1.1, C1.2 and C1.4, including the value `⊤` in C1.1 |
| admissible β (153) | `IsAdmissibleProfile` | Ladder/Rungs.lean:115 | matches, word for word (truncated subtraction in `ℕ∞`). Now constrained from both sides: 1.1(i)/(ii) prove that profiles satisfy it, and 1.1(iii) needs it to recover `β` |
| U_β, β^U (154) | `ofProfile`, `profileOf` | Ladder/Rungs.lean:119, 123 | match. Now used by 1.1(i)–(iii) and, through `profileOf_principalUpSet` (Profiles.lean:156), by C1.2 and C1.4 |
| ρ (155) | `rhoOf` | Ladder/Rungs.lean:128 | matches; it is only the "equivalent notation" of the spec. No theorem of the spec uses ρ, so its only uses are its equivalence lemmas from M2. This is not a gap |
| N_S, N_T (157) | `Problem.onsetS`, `Problem.onsetT` | Ladder/Rungs.lean:193, 197 | match. Now characterised by 1.4(i)–(ii), and computed in C1.1–C1.4 (values 2, 2, ⊤, 4 for `N_S`; ⊤, 2, ⊤, 4 for `N_T`) and in `E1.onsets` |
| ↑p (149) | `principalUpSet` | Ladder/Rungs.lean:105 | matches; used by C1.2 and C1.4 |
| digraph problem (124) | `Digraph.problem` | Basic/Properties.lean:199 | matches (checked with `#print`) |
| E1 (186) | `E1.State`, `E1.edges`, `E1.E`, `E1.problem` | Ladder/Onsets.lean:352, 362, 366, 372 | exactly the system of the spec (§3.2) |
| C1.2–C1.4 systems (422–424) | `C12`, `C13`, `C14`: `edges`, `E`, `problem` | Controls.lean:252/256/262, 302/306/312, 359/363/369 | exactly the systems of the spec (§3.2) |

## 5. Representation notes 28–31

| Note | Change | Equivalence lemma (file:line) | Verdict |
|---|---|---|---|
| 28 | In 1.4(ii), `N ≥ 1` is `[NeZero N]` for `S_N` and `1 ≤ N` for `WTC_N`; `N_S` and `N_T` are compared with `(N : ℕ∞)` | `neZero_iff_one_le` (Basic/Properties.lean:28) | ok. The note's claim that the hypothesis cannot be dropped is correct: `N_T ≥ 1` always (`one_le_onsetT`), while `WTC_0` holds, for example, when `X_f = ∅` |
| 29 | E1: the states are the type `E1.State`; `E` is membership in a `Finset` of pairs; `{(a,N) ∈ Ω : a ≥ 1}` is `{p \| p ∈ Omega ∧ 1 ≤ p.1}`; `(z)` is `![z]`; `{c,z}` is a `Set` literal | none needed: each is the literal reading | ok |
| 30 | "exactly one element" is `∃ x₀, ∀ x, x = x₀`; `N_S ∈ {1,∞}` is a disjunction | `exists_forall_eq_iff_nonempty_unique` (Ladder/Onsets.lean:454): `(∃ x₀, ∀ x, x = x₀) ↔ Nonempty (Unique X)` | ok; axiom-free |
| 31 | Controls: `Fin 4` and `Fin 2`; `Finset` edges; feasible and reach sets computed as `Finset`s; the profile sequences as `∀ a, β_a = ↑(k − a)`; `(c,z)` is `![c, z]` | `Digraph.feasible_eq_iterF`, `Digraph.reach_eq_iterR` (Onsets.lean:287, 294) turn the `Finset`s into `X_N` and `R_b`; `rung_iff_finset`, `rung_iff_le_add` (Onsets.lean:273, 324) | ok. The `Finset` form appears only inside the proofs. Every control *statement* is about the spec's `Set`-valued `X_N`, `R_b`, `𝒯`, `β`, `N_S` and `N_T` (§3.2) |

## 6. Fixes for M3-1 to M3-5 of `docs/REVIEW_M3.md`

| Finding | Recommendation | What was done (file:line) | Verdict |
|---|---|---|---|
| M3-1 | add the five cited lemmas to `auditSupport` (the two state types optional) | All seven were added: `J_leaf`, `J_node`, `firstInput_node` (Audit.lean:123–124); `ereal_coe_sub_add`, `ereal_sub_add_le_sub_add` (:133); `ERState`, `ER2State` (:135). For M4, THEOREM_MAP cites none of the 33 new declarations that are not in the audit list (all 33 are clean, §8), so the principle still holds | **done** |
| M3-2 | make the classification of the D3 remark consistent | Spec revision 4 lists the D3 remark and the D4 bound as endpoints (spec:460, 465). `cl_iff_exists_terminalLaw` and `bot_lt_J` are in `auditEndpoints` (Audit.lean:61, 63), in THEOREM_MAP's endpoint tables (:79, :86), and counted as endpoints in VALIDATION.md:69–71 | **done**; consistent (§6.1) |
| M3-3 | cite `rep_iff_of_le` in the module docstring | Committed.lean:22–25 now cites `rep_iff_of_le` (for `Rep`) and `mem_warmClass_iff_of_le` (for `W_b`) | **done** |
| M3-4 | reword the `decide` rule, or record C4.1/C4.2 as accepted | spec:417 (revision 4): "`decide` may be used where the definitions involved are computable". CLAUDE.md:35–37 follows it. THEOREM_MAP.md:343–344 records the resolution | **done** |
| M3-5 | point the M3 reviewer record to the review file | THEOREM_MAP.md:317–348 now only links the review files and lists the resolutions; the implementer-written records were removed. Spec revision 4 (spec:501) and CLAUDE.md:38–41 make this the rule. The endpoint tables' last column is now labelled "Prover's note" (for example THEOREM_MAP.md:104), which keeps the Prover's own remarks apart from review conclusions | **done** |

Every finding of `REVIEW_M1_M2.md` and `REVIEW_M3.md` is recorded with its resolution in THEOREM_MAP.md:322–346, as spec §12.7 (spec:492) requires.

### 6.1 Endpoint list and counts

| Source | Endpoints | Supporting | Total |
|---|---|---|---|
| `scripts/Audit.lean`, live run | 73 | 169 | 242 |
| VALIDATION.md:67–72 and :327 | 73 | 169 | 242 |
| THEOREM_MAP endpoint tables | 74 names = the 73 audited endpoints + the M5 placeholder `onset_pair_realised` (THEOREM_MAP.md:114, no file or line) | — | — |

**Comparison with spec §11.**
- The 73 audited endpoints are:
  - the 62 §11 names that belong to M1–M4;
  - the three declarations for the remarks of 2.3 and 3.2 (`value_bot_lt_of_nonneg`, `value_bot_lt_of_finite`, `gamma_attained_of_finite`);
  - the 8 controls proved so far.

  This is how VALIDATION.md:69–71 describes them.
- The §11 names that are not audited are exactly the M5 items `realisation`, `rung_implication_iff` and `onset_pair_realised`, plus the M6–M8 items.

**Axiom breakdown.** The live run has 227 declarations with `[propext, Classical.choice, Quot.sound]`, 4 with `[propext, Quot.sound]` (the edge `Finset`s of E1, C1.2, C1.3 and C1.4), 1 with `[propext]` (`neZero_iff_one_le`), and 10 with none. VALIDATION.md:77–80 gives the same numbers and the same declarations.

**Arithmetic.** Since the M3 review: +20 endpoints, namely the 19 of M4 plus the D3 remark moved from the supporting list. +57 supporting declarations: 51 new M4 declarations, plus the 7 of M3-1, minus the D3 remark. That gives 165 + 77 = 242.

## 7. No gaps (spec §12.2)

Run from the project root:

```
grep -rnwE "sorry|admit|native_decide|implemented_by|unsafe|axiom" LeanMPCTheorems LeanMPCTheorems.lean scripts
grep -rniE "sorry|admit|native|implemented_by|unsafe|axiom" LeanMPCTheorems LeanMPCTheorems.lean scripts
grep -rnE "\bopaque\b|@\[extern|\bextern\b|set_option|\bmacro\b|\belab\b|\bsyntax\b|debug\.|skipKernel|ofReduceBool|trustCompiler|partial def|@\[csimp|run_tac" LeanMPCTheorems LeanMPCTheorems.lean scripts
```

**Results.**
- The first two searches match only in `scripts/Audit.lean`: the doc comment (lines 4–8), the call to `collectAxioms` (line 167), and message strings (lines 172–175). None of these is a declaration.
- The third search finds nothing.

**`decide`.** It is used 8 times in Ladder/Onsets.lean and 14 times in Controls.lean. Every use is on computable `Finset` computations over `Fin n` or `E1.State`, or on small closed propositions, which spec:417 permits. `native_decide` does not occur.

**Decidability instances (spec:505).**
- No endpoint carries a decidability instance; `#check` with `pp.explicit` confirms this for 1.4(iv).
- The generic binders `[DecidableEq V] [DecidableRel E]` appear only in the auxiliary `Finset` section of Ladder/Onsets.lean (line 229).
- The only instances declared are for concrete finite systems: E1 (Onsets.lean:354, 369) and C1.2–C1.4 (Controls.lean:259, 309, 366).

## 8. Axioms (spec §12.3) and M1–M3 regression

**Project audit.**
- `lake env lean scripts/Audit.lean` exits with code 0 and ends with `axiom audit passed: 73 endpoints and 169 supporting declarations use only propext, Classical.choice, Quot.sound`.
- All 242 `ok` lines and the final line are identical to the output recorded in VALIDATION.md:85–327.

**M1–M3 regression.**
- The scratch file of the M1–M2 review (56 `#print axioms`, 40 `#check`) and the scratch file of the M3 review (66 `#print axioms`, 19 `#check`, 16 `#print`) were both run again.
- Both outputs are byte-identical to the earlier runs.
- So none of the M1–M3 statements checked before has changed, and neither have their axioms, the D4 definitions, or the C4.1/C4.2 systems.

**Independent `#print axioms`.** These are the 103 declarations added since the M3 review: 14 in Ladder/Profiles.lean, 63 in Ladder/Onsets.lean, and 26 in Controls.lean, including the auto-generated instances found with `#synth`.
- **Results.** All use only permitted axioms. The 7 with `[propext, Quot.sound]` are the 4 edge `Finset`s and the 3 generic `iterate_*` lemmas. The 3 with none are `E1.State`, its derived `DecidableEq` instance, and `exists_forall_eq_iff_nonempty_unique`.
- **Not in Audit.lean.** 33 of the 103 are not listed in `Audit.lean`. They are covered through the endpoints that use them, THEOREM_MAP cites none of them, and all are clean.

```
'MPC.iInf_natCast_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.iInf_natCast_eq_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.natCast_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.profile_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.profile_eq_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.profileOf_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.profileOf_eq_top_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.IsAdmissibleProfile.le_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.profile_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.trueRungs_eq_ofProfile' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.ofProfile_profileOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.profileOf_ofProfile' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.profile_eq_profileOf_trueRungs' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.profileOf_principalUpSet' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.mem_feasible_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.mem_feasible_succ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.cost_eq_zero_of_isFeasibilityOnly' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.value_eq_zero_of_isFeasibilityOnly' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Problem.rung_iff_of_isFeasibilityOnly' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.one_le_onsetS' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.onsetS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.le_onsetS' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.one_le_onsetT' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.onsetT_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.le_onsetT' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.shiftProp_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.wtc_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.shiftProp_of_wtc' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.shiftProp_iff_onsetS_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.wtc_iff_onsetT_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.onsetS_le_onsetT' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.onsetS_eq_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.onsetS_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.onsetS_eq_top_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.onsetT_eq_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.onsetT_eq_top_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.onsets_of_trueRungs_eq_principal' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.mem_feasible_succ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.feasible_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.mem_reach_succ_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.rung_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.wtc_iff_terminalLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.stepF' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.stepR' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.feasible_succ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.reach_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.reach_succ_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.feasible_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.reach_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.rung_iff_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.iterF' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.iterR' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.feasible_eq_iterF' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.reach_eq_iterR' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.iterate_stable' depends on axioms: [propext, Quot.sound]
'MPC.Digraph.iterate_min' depends on axioms: [propext, Quot.sound]
'MPC.Digraph.iterate_min_succ' depends on axioms: [propext, Quot.sound]
'MPC.Digraph.rung_iff_le_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.trueRungs_eq_principal_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.E1.State' does not depend on any axioms
'MPC.E1.instDecidableEqState' does not depend on any axioms
'MPC.E1.instFintypeState' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.E1.edges' depends on axioms: [propext, Quot.sound]
'MPC.E1.E' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.E1.instDecidableRelStateE' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.E1.problem' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.E1.feasible_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.E1.feasible_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.E1.feasible_ge_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.E1.reach_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.E1.rung_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.E1.trueRungs' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.E1.onsets' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.E1.no_terminalLaw' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.E1.feasibleSets' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.exists_forall_eq_iff_nonempty_unique' does not depend on any axioms
'MPC.onsetS_of_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.profile_onsets_of_principal' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C12.edges' depends on axioms: [propext, Quot.sound]
'MPC.Controls.C12.E' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C12.instDecidableRelFinOfNatNatE' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C12.problem' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C12.feasible_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C12.rung_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C13.edges' depends on axioms: [propext, Quot.sound]
'MPC.Controls.C13.E' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C13.instDecidableRelFinOfNatNatE' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C13.problem' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C13.feasible_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C13.iterF_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C13.iterF_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C13.not_rung' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C1_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C14.edges' depends on axioms: [propext, Quot.sound]
'MPC.Controls.C14.E' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C14.instDecidableRelFinOfNatNatE' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C14.problem' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C14.feasible_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C14.rung_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C1_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C2_1' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 9. Build (spec §12.1)

- `lake build`: `Build completed successfully (3188 jobs)`. The build was already up to date, and no warning was replayed.
- Fresh elaboration of each source file with `lake env lean <file>`: exit code 0 and no messages for all 12 files:
  - the 11 modules under `LeanMPCTheorems/`, including the new `Ladder/Profiles.lean` and `Ladder/Onsets.lean`;
  - `LeanMPCTheorems.lean`.
- The reviewer did not delete build outputs, so no clean rebuild was made. VALIDATION.md records the Prover's clean rebuild.

## 10. File/line entries of THEOREM_MAP

- **Tables.** A script compared every file/line entry with the declaration lines in the sources: 239 entries in the endpoint, definition and auxiliary-lemma tables, including the line numbers given in parentheses.
  - All entries are correct.
  - Five names the script flagged at lines 68, 91 and 118 are not declarations. They are the words `U`, `N`, `s`, `P_g` and `z` in the "Prover's note" text; the declarations on those rows matched.
- **Checked by hand.** For the rows of the C1.2–C1.4 systems (THEOREM_MAP.md:172–174), the script checked only `problem`. The `edges` and `E` lines were confirmed by grep: Controls.lean:252/256, 302/306, 359/363.
- **Prose references.** The references in notes 1–31 were checked by grep, including the new Onsets.lean:454 (note 30) and Committed.lean:109, 116, 126 after the M3-3 edit. All are correct.

## 11. Requested actions

The task instructions said not to edit existing files, so the actions below are left to the owners named.

| Owner | Action | Finding |
|---|---|---|
| Prover | Add M4's multi-part items to THEOREM_MAP note 18. | M4-1 |
| Leader | In CLAUDE.md: update the milestone heading to revision 4 (line 50), add the review link to the M3 row (line 58), and renumber hard rules 9–11 (lines 35–42). | M4-2 |
| Prover | Link this file from THEOREM_MAP's reviewer record (line 348, "M4: awaiting review") and update the M4 status at THEOREM_MAP.md:16, VALIDATION.md:11 and CLAUDE.md:59. | — |
