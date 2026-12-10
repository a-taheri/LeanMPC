# Review of milestone M5

Reviewer report (spec §13, role *Reviewer*), 2026-12-09.

**Scope.** This review covers:
- the three M5 endpoints of `docs/THEOREM_MAP.md` (Theorem 1.2, Theorem 1.3 and Theorem 1.4(iii)) and the definitions they rest on, including what "finite digraph problem" means, the universes in 1.3(ii), and the hypotheses of 1.4(iii);
- representation notes 32–35 and their equivalence lemmas, including `List.TFAE`;
- whether THEOREM_MAP records the Leader's decision to place 1.4(iii) in `Ladder/Realisation.lean`;
- the fixes for M4-1 and M4-2 of `docs/REVIEW_M4.md`;
- gaps, axioms, build, THEOREM_MAP file/line entries, agreement of Audit.lean, THEOREM_MAP and VALIDATION, and a re-run of the earlier scratch files.

**Reference.** `MPC_Six_Theorems_Lean_Spec.md`, "Version 2026-12-09, revision 4" (spec:3). The file is unchanged since the M4 review: same modification time (13:51:51) and same size (37 376 bytes). "spec:N" means line N of that file. Lean file paths are relative to `LeanMPCTheorems/`.

**Environment.** Lean 4.36.0 (commit `611c117`). Mathlib at tag `v4.36.0`, as pinned in `lake-manifest.json`.

**Constraints.** The reviewer changed no existing file. Every Lean check ran from a scratch file outside the repository that contains only `#print`, `#print axioms` and `#check` commands.

---

## 1. Verdict

| Check | Result |
|---|---|
| M5 statements | **All three endpoints match spec revision 4** (§3). |
| "Finite digraph problem" | In all three endpoints it is `Digraph.problem V E T` with `V : Type`, a `Fintype V` argument, `E : V → V → Prop` and `T : Set V`, with no further condition on `E` or `T`. This was confirmed with `pp.explicit` and `pp.universes` (§3). |
| 1.3(ii) | Quantifies over `X U : Type` and `P : Problem X U` (`Problem.{0,0}`). |
| 1.4(iii) hypotheses | Exactly `1 ≤ p`, `p ≤ q` and `p = 1 → q = 1`, with `p q : ℕ∞`. |
| Representation notes 32–35 | Each one has a proved equivalence lemma or needs none. `List.TFAE` is by definition "any two members are equivalent" (§5). |
| Module of 1.4(iii) | Recorded in THEOREM_MAP (note 34, the M4 and M5 tables), CLAUDE.md, README and the module docstring (§5). |
| Fixes M4-1, M4-2 | Both were applied as recommended (§6). |
| Endpoint list and counts | Audit.lean, THEOREM_MAP and VALIDATION agree: 76 endpoints and 188 supporting declarations, 264 in all (§6.1). |
| M1–M4 unchanged | All three earlier scratch files were run again, and their outputs are byte-identical to the earlier runs (§8). |
| No gaps (spec §12.2) | None found (§7). |
| Axioms (spec §12.3) | `#print axioms` ran on all 27 declarations added since the M4 review. 18 use `[propext, Classical.choice, Quot.sound]`, 1 uses `[propext]`, and 8 use none. The audit passes, and its output matches VALIDATION.md line for line (§8). |
| Build (spec §12.1) | `lake build` succeeds. All 13 source files re-elaborate with no error and no warning (§9). |
| THEOREM_MAP file/line entries | All correct (§10). |

**M5 passes review.** None of the three findings affects a statement or a proof:
- one minor finding (audit coverage, as in M3-1);
- one nit about documentation;
- one observation for the Leader.

## 2. Findings

| # | Severity | Summary |
|---|---|---|
| M5-1 | Minor (audit coverage, like M3-1) | Two lemmas that THEOREM_MAP cites by name are not listed in `scripts/Audit.lean`. |
| M5-2 | Nit (documentation) | Note 35 gives `M = i + β_i − 1`, which is wrong when `β_i = ∞`, and one row of the definitions table is out of place. |
| M5-3 | Observation (Leader) | The spec text still places 1.4(iii) in `Ladder/Onsets`. |

### M5-1. Two cited lemmas are not in the audit list

- **Missing lemmas:**

  | Declaration | Location | Cited at |
  |---|---|---|
  | `Digraph.mem_feasible_succ_of_loop` | Ladder/Realisation.lean:36 | THEOREM_MAP.md:346 |
  | `Digraph.Cycle.mem_reach` | Ladder/Realisation.lean:265 | THEOREM_MAP.md:349 |

- **Where they are missing.** Neither is in `auditEndpoints` or `auditSupport` (scripts/Audit.lean:20–172). The other lemmas on the same two rows are listed: `mem_reach_of_loop` and `mem_feasible_of_loop` at :166, `Cycle.mem_feasible` and `Cycle.not_rung` at :172.
- **Reviewer check.** `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for both (§8).
  - The endpoints that use them are fully covered, because `collectAxioms` follows dependencies.
  - The finding applies the principle agreed under M3-1: declarations that THEOREM_MAP cites by name belong in the audit list.
  - The three other new declarations missing from `Audit.lean` (`Gadget.w_loop`, `Gadget.r_loop` and `Gadget.w_mem_feasible`) are not cited, and all are clean.
- **Recommendation (Prover).** Add both lemmas to `auditSupport` and update the counts in VALIDATION.md (to 190 supporting and 266 in all).

### M5-2. Note 35 and the definitions table

- **Note 35 (THEOREM_MAP.md:307–312).** It describes the gadget for column `i` with `M = i + β_i − 1`. That expression is undefined when `β_i = ∞`.
  - The code (Ladder/Realisation.lean:311) sets `M i = i + ((β i).toNat − 1)`. Since `ENat.toNat ⊤ = 0`, this gives `M = i` when `β_i = ∞`.
  - In that case `inf` holds, and `Gadget.rung_iff` makes `M` irrelevant. The construction is therefore correct; only the description is imprecise.
- **Definitions table (THEOREM_MAP.md:179–185).** The new Theorem 1.2 rows (182–184) were inserted between the C1.3 row (181) and the C1.4 row (185), which separates the C1.4 row from C1.2 and C1.3.
- **Recommendation (Prover).** Write `M = i + (β_i − 1)` for `β_i < ∞`, and `M = i` for `β_i = ∞`. Move the C1.4 row after the C1.3 row.

### M5-3. The spec text still places 1.4(iii) in `Ladder/Onsets`

- **The decision.** The Leader allowed `onset_pair_realised` to live in `Ladder/Realisation.lean`, because its proof uses Theorem 1.2 and `Ladder/Realisation` imports `Ladder/Onsets`.
- **Where it is recorded.** THEOREM_MAP records this in note 34 (THEOREM_MAP.md:303–306), in the M4 table (:114, with file and line) and in the M5 table (:133). CLAUDE.md:60, README.md:37 and :47, and the module docstring (Ladder/Realisation.lean:13–15) record it too.
- **What the spec still says.** The spec names `Ladder/Onsets` in three places: §2 (spec:66, "Theorems 1.4 and 1.5"), the module column of §11 (spec:455), and the modules of M5 in §13 (spec:518).
- **Recommendation (Leader).** At the next revision, update these three places so that the spec and the map agree, as was done for A-1 and A-2. Until then, note 34 is the record of an accepted decision that spec §12.7 asks for.

---

## 3. M5 endpoints: Lean statement against spec revision 4

**Method.** Each endpoint's elaborated type was printed with `#check @name`, and again with `pp.explicit` and `pp.universes`, then compared with the spec text.

| Item (spec line) | Declaration | File:line | Elaborated statement | Verdict |
|---|---|---|---|---|
| 1.2 (173) | `realisation` | Ladder/Realisation.lean:355 | `∀ S : Set (ℕ × ℕ), IsUpSet S → ∃ (V : Type) (_ : Fintype V) (E : V → V → Prop) (T : Set V), (Digraph.problem V E T).trueRungs = S` | exact. "For every up-set U ⊆ Ω" is `IsUpSet S`, which includes `S ⊆ Ω` (note 9). The witness is a finite digraph problem as defined below |
| 1.3 (175–178) | `rung_implication_iff` | Ladder/Realisation.lean:367 | `∀ p q : ℕ × ℕ, p ∈ Omega → q ∈ Omega → List.TFAE [p ≤ q, ∀ (X U : Type) (P : Problem X U), p ∈ 𝒯(P) → q ∈ 𝒯(P), ∀ (V : Type) [Fintype V] (E : V → V → Prop) (T : Set V), p ∈ 𝒯(P(V,E,T)) → q ∈ 𝒯(P(V,E,T))]` | exact. `p ≤ q` is Mathlib's componentwise order on `ℕ × ℕ` (`Prod.instLE_mathlib`, shown with `pp.explicit`), as D1.1 requires. (ii) quantifies over every problem whose state and input types are in `Type` (`Problem.{0,0}`). (iii) quantifies over every finite digraph problem, including every `Fintype` instance |
| 1.4(iii) (183) | `onset_pair_realised` | Ladder/Realisation.lean:389 | `∀ p q : ℕ∞, 1 ≤ p → p ≤ q → (p = 1 → q = 1) → ∃ (V : Type) (_ : Fintype V) (E : V → V → Prop) (T : Set V), (Digraph.problem V E T).onsetS = p ∧ (Digraph.problem V E T).onsetT = q` | exact. The hypotheses are exactly `1 ≤ p`, `p ≤ q` and `p = 1 ⇒ q = 1`. The values `p = ⊤` and `q = ⊤` are allowed, as in the spec |

**"Finite digraph problem."** In all three statements it is `Digraph.problem.{0} V E T` with:
- `V : Type`;
- a `Fintype V` argument (existential in 1.2 and 1.4(iii), universal in 1.3(iii));
- an arbitrary relation `E : V → V → Prop` and an arbitrary `T : Set V`.

There is no `DecidableRel`, no `DecidableEq`, and no condition on `E` or `T`. This is D0.7 (spec:124) with "finite type" read as `Fintype` (note 7). In the existential statements, `Digraph.problem` is applied to the instance that the existential produces.

**Other checks:**
- Every endpoint has a docstring with its item number (Realisation.lean:353, 364, 387).
- The names are the defaults of spec §11 (spec:453–455).
- The statements are proved, so they hold in the degenerate cases: `U = ∅` (realised by the 2-cycle), `U = Ω` (empty vertex type `Fin 0 × …`), `p = q`, and `p = q = ⊤`.

**Definitions the endpoints rest on.**
- `Digraph.problem` (Basic/Properties.lean:199), `Problem.trueRungs` (Ladder/Rungs.lean:184), `IsUpSet` (:101), `Omega` (:97), `principalUpSet` (:105), and `onsetS`/`onsetT` (:193, :197) were printed again and are unchanged. They match D0.7, D1.1 and D1.3, as found in the earlier reviews.
- The witness constructions are auxiliary definitions; the spec prescribes no construction for 1.2. They are: `Digraph.unionE`, `unionT` (Realisation.lean:68, 72); `Gadget.Vtx`, `Gadget.E`, `Gadget.T` (:124, :129, :139); `Cycle.E`, `Cycle.T` (:240, :244).

## 4. Theorems 1.2–1.4(iii) and the definitions behind them: non-vacuity

- **Theorem 1.2** realises every up-set by a finite digraph. Its proof goes through Theorem 1.1(ii) (`ofProfile_profileOf`) and the new lemma `exists_digraph_rung_iff` (Realisation.lean:292: every admissible `β` is the profile of a finite digraph).
  - This constrains `IsAdmissibleProfile`, `ofProfile` and `profileOf` further: an admissibility condition that admitted too much would make `exists_digraph_rung_iff` unprovable.
- **Theorem 1.3** uses 1.2 with `principalUpSet p`.
- **Theorem 1.4(iii)** uses 1.2 with the up-set `{(a,N) ∈ Ω : (p ≤ a+1 ∧ p ≤ N) ∨ q ≤ N}` (note 34), together with Lemma 1.1(4).
  - It therefore exercises `onsetS` and `onsetT` on every admissible pair, including the infinite values.
- §13 assigns no control to M5 (spec:518).

## 5. Representation notes 32–35

| Note | Change | Equivalence lemma (file:line) | Verdict |
|---|---|---|---|
| 32 | "there is a finite digraph problem P with …" is `∃ (V : Type) (_ : Fintype V) (E : V → V → Prop) (T : Set V), … (Digraph.problem V E T) …`; `V` lives in `Type`; the hypotheses of 1.4(iii) | none needed: this is D0.7 with note 7 (`Fintype`), and the universe `Type` is the one of 1.3(ii) | ok; confirmed with `pp.universes` (§3) |
| 33 | 1.3: "for `p, q ∈ Ω` the following are equivalent" becomes `p ∈ Omega → q ∈ Omega → List.TFAE [(i), (ii), (iii)]` | `List.TFAE` is *defined* as `fun l => ∀ x ∈ l, ∀ y ∈ l, x ↔ y` (checked with `#print`), so "any two members are equivalent" holds by definition. Mathlib's `List.tfae_cons_cons : (a :: b :: l).TFAE ↔ (a ↔ b) ∧ (b :: l).TFAE` gives the chained form | ok |
| 34 | module of 1.4(iii): Ladder/Realisation instead of Ladder/Onsets | — | ok; recorded as an accepted decision (see M5-3 for the spec text) |
| 35 | the construction behind 1.2 | none needed: auxiliary. `exists_digraph_rung_iff` (Realisation.lean:292), `trueRungs_eq_ofProfile_of` (:54), `Gadget.rung_iff` (:208), `union_rung_iff` (:106) and `Cycle.not_rung` (:271) are proved and clean | ok (wording: M5-2) |

## 6. Fixes for M4-1 and M4-2 of `docs/REVIEW_M4.md`

| Finding | Recommendation | What was done (file:line) | Verdict |
|---|---|---|---|
| M4-1 | add M4's multi-part items to note 18 | THEOREM_MAP.md:240–242 now lists the conjunctions 1.1(ii), 1.1(iii), 1.5(ii) and 1.5(iii), and the split items 1.1(i), 1.4(i), 1.4(ii) and 1.5(i) | **done** |
| M4-2 | CLAUDE.md: heading, M3 row, rule numbering | CLAUDE.md:50 reads "Milestones (spec §13, revision 4)". CLAUDE.md:58 links `docs/REVIEW_M3.md` (and M4 links `docs/REVIEW_M4.md`). The hard rules are numbered 1–11 in order (CLAUDE.md:14–40) | **done** |
| (§11 of that review) | link the M4 review and update the M4 status | THEOREM_MAP.md:16 and :383–388, VALIDATION.md:11 and CLAUDE.md:59 | **done** |

Every finding of the earlier reviews is recorded with its resolution in THEOREM_MAP.md:357–388, as spec §12.7 (spec:492) requires.

### 6.1 Endpoint list and counts

| Source | Endpoints | Supporting | Total |
|---|---|---|---|
| `scripts/Audit.lean`, live run | 76 | 188 | 264 |
| VALIDATION.md:68–75 and :353 | 76 | 188 | 264 |
| THEOREM_MAP endpoint tables | 76 names, identical to `auditEndpoints` | — | — |

**Comparison with spec §11.** The 76 audited endpoints are:
- the 65 §11 names of M1–M5;
- the three declarations for the remarks of 2.3 and 3.2;
- the 8 controls proved so far.

The §11 names that are not audited are exactly the M6–M8 items (`Example1.*`, `FinRobust.*`, `Counter.*`, `DualRail.*`, `Nominal.*`, `Wielandt.onset`, `CT.*`, `Rot.*`).

**Axiom breakdown.** The live run has 242 declarations with `[propext, Classical.choice, Quot.sound]`, 4 with `[propext, Quot.sound]` (the four edge `Finset`s), 2 with `[propext]` (`neZero_iff_one_le` and `Digraph.Gadget.T`), and 16 with none. VALIDATION.md:79–84 gives the same numbers and lists the same declarations.

**Arithmetic.** Since the M4 review: +3 endpoints, and +19 supporting declarations (27 new, minus 3 endpoints, minus 5 not listed; see M5-1). That gives 242 + 22 = 264.

## 7. No gaps (spec §12.2)

Run from the project root:

```
grep -rnwE "sorry|admit|native_decide|implemented_by|unsafe|axiom" LeanMPCTheorems LeanMPCTheorems.lean scripts
grep -rniE "sorry|admit|native|implemented_by|unsafe|axiom" LeanMPCTheorems LeanMPCTheorems.lean
grep -rnE "\bopaque\b|@\[extern|\bextern\b|set_option|\bmacro\b|\belab\b|\bsyntax\b|debug\.|skipKernel|ofReduceBool|trustCompiler|partial def|@\[csimp|run_tac" LeanMPCTheorems LeanMPCTheorems.lean scripts
```

**Results.**
- The first search matches only the doc comment and message strings of `scripts/Audit.lean` (lines 7, 185, 186). None of these is a declaration.
- The second search, restricted to the library, finds nothing.
- The third search finds nothing.
- `Ladder/Realisation.lean` uses no `decide`, declares no instance, and has no decidability binder. Its one `classical` (line 303) is a tactic inside a proof, which convention C9 permits.

## 8. Axioms (spec §12.3) and M1–M4 regression

**Project audit.**
- `lake env lean scripts/Audit.lean` exits with code 0 and ends with `axiom audit passed: 76 endpoints and 188 supporting declarations use only propext, Classical.choice, Quot.sound`.
- All 264 `ok` lines and the final line are identical to the output recorded in VALIDATION.md:89–353.

**M1–M4 regression.** The three earlier scratch files were run again:
- M1–M2: 56 `#print axioms`, 40 `#check`;
- M3: 66 `#print axioms`, 19 `#check`, 16 `#print`;
- M4: 103 `#print axioms`, 24 `#check`, 17 `#print`.

All three outputs are byte-identical to the earlier runs. So none of the M1–M4 statements checked before has changed, and neither have their axioms or the printed definitions (D4, E1, the control systems, D1.2–D1.3).

**Independent `#print axioms`.** These are the 27 declarations of `Ladder/Realisation.lean`, all of them new; the module declares no instances. All use only permitted axioms.

```
'MPC.Digraph.mem_feasible_succ_of_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.mem_reach_of_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.mem_feasible_of_loop' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.trueRungs_eq_ofProfile_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.unionE' does not depend on any axioms
'MPC.Digraph.unionT' does not depend on any axioms
'MPC.Digraph.union_mem_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.union_mem_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.union_rung_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.Gadget.Vtx' does not depend on any axioms
'MPC.Digraph.Gadget.E' does not depend on any axioms
'MPC.Digraph.Gadget.T' depends on axioms: [propext]
'MPC.Digraph.Gadget.w_loop' does not depend on any axioms
'MPC.Digraph.Gadget.r_loop' does not depend on any axioms
'MPC.Digraph.Gadget.w_mem_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.Gadget.v_mem_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.Gadget.v_mem_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.Gadget.rung_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.Cycle.E' does not depend on any axioms
'MPC.Digraph.Cycle.T' does not depend on any axioms
'MPC.Digraph.Cycle.mem_feasible' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.Cycle.mem_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Digraph.Cycle.not_rung' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.exists_digraph_rung_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.realisation' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.rung_implication_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.onset_pair_realised' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 9. Build (spec §12.1)

- `lake build`: `Build completed successfully (3190 jobs)`. The build was already up to date, and no warning was replayed.
- Fresh elaboration of each source file with `lake env lean <file>`: exit code 0 and no messages for all 13 files:
  - the 12 modules under `LeanMPCTheorems/`, including the new `Ladder/Realisation.lean`;
  - `LeanMPCTheorems.lean`.
- The reviewer did not delete build outputs, so no clean rebuild was made. VALIDATION.md:32–51 records the Prover's clean rebuild.

## 10. File/line entries of THEOREM_MAP

- **Tables.** A script compared every file/line entry with the declaration lines in the sources: 267 entries in the endpoint, definition and auxiliary-lemma tables, including the line numbers given in parentheses.
  - All entries are correct, including the new rows: THEOREM_MAP.md:114, 131–133, 182–184 and 345–349.
  - Eight names the script flagged are not declarations. They are notation in the text columns: `U`, `N`, `s` (line 68), `P_g` (91), `z` (118), and `v_d`, `w`, `r` (182). The declarations on those rows matched.
- **Unchanged since M4.** `Controls.lean` has not changed since the M4 review, where the `edges` and `E` lines of the C1.2–C1.4 rows were checked by hand.
- **Prose references.** The references in notes 1–35 were checked, including the new Realisation.lean:292 in note 35. All are correct.

## 11. Requested actions

The task instructions said not to edit existing files, so the actions below are left to the owners named.

| Owner | Action | Finding |
|---|---|---|
| Prover | Add `Digraph.mem_feasible_succ_of_loop` and `Digraph.Cycle.mem_reach` to `auditSupport`, re-run the audit, and update VALIDATION.md (190 supporting, 266 in all). | M5-1 |
| Prover | Correct the value of `M` for `β_i = ∞` in note 35, and move the C1.4 row of the definitions table after the C1.3 row. | M5-2 |
| Leader | At the next spec revision, change the module of 1.4(iii) to `Ladder/Realisation` in §2 (spec:66), §11 (spec:455) and §13 (spec:518). | M5-3 |
| Prover | Link this file from THEOREM_MAP's reviewer record (line 390, "M5: awaiting review"), and update the M5 status at THEOREM_MAP.md:17, VALIDATION.md:11 and CLAUDE.md:60. | — |
