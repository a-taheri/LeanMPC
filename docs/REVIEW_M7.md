# Review of milestone M7

Reviewer report (spec §13, role *Reviewer*), 2026-12-09.

**Scope.** This review covers:
- the 19 M7 entries of `docs/THEOREM_MAP.md`: Theorems 5.1–5.3, 5.4a–c and 5.5(a)–(b), the D5.3 presentations, and controls C5.1–C5.3;
- the definitions of D5.1–D5.3 and of the Wielandt system;
- representation notes 40–45 and their equivalence lemmas, including `Nominal.preR_sUnion`, which the Prover labels stronger than the spec;
- which parts of Theorem 5 are left out;
- the fixes for M6-1 and M6-2 of `docs/REVIEW_M6.md`;
- gaps, axioms, build, THEOREM_MAP file/line entries, agreement of Audit.lean, THEOREM_MAP and VALIDATION, and a re-run of the earlier scratch files.

**Reference.** `MPC_Six_Theorems_Lean_Spec.md`, "Version 2026-12-09, revision 5" (spec:3). The file is unchanged since the M6 review: same modification time (18:57:20) and same size (37 930 bytes). Theorem 5 is at spec:300–351, the controls at spec:431–433, §11 at spec:471–478, and M7 at spec:523. "spec:N" means line N of that file. Lean file paths are relative to `LeanMPCTheorems/`.

**Environment.** Lean 4.36.0 (commit `611c117`). Mathlib at tag `v4.36.0`, as pinned in `lake-manifest.json`.

**Constraints.** The reviewer changed no existing file. Every Lean check ran from a scratch file outside the repository that contains only `#print`, `#print axioms` and `#check` commands.

---

## 1. Verdict

| Check | Result |
|---|---|
| M7 statements | **All 19 entries match spec revision 5**: 18 are exact, and `preR_sUnion` is stronger than the spec (it drops the nominal hypothesis; §3, M7-3). Every point listed in the task holds (§3.3). |
| Definitions | `FinRobust`, `CPre`, `X_N`, `RSF_N`, `N^r_S`, nominal systems, `R`, `Y_N`, `Pre_R`, the counter `C_k`, the dual-rail system, and `W_n` all match spec:302–330 and spec:350, checked with `#print` (§4). |
| Representation notes 40–45 | Each one has a proved equivalence lemma or needs none (§5). |
| Parts of Theorem 5 left out | Only the D5.1 remark, the complexity classification of 5.4, and 5.5(c). These are exactly the parts the spec excludes (§6). THEOREM_MAP records only the first of the three (M7-1). |
| Fixes M6-1, M6-2 | Both were applied as recommended (§7). |
| Endpoint list and counts | Audit.lean, THEOREM_MAP and VALIDATION agree: 104 endpoints and 251 supporting declarations, 355 in all (§7.1). |
| M1–M6 unchanged | All five earlier scratch files were run again, and their outputs are byte-identical to the earlier runs (§9). |
| No gaps (spec §12.2) | None found (§8). |
| Axioms (spec §12.3) | `#print axioms` ran on all 79 declarations added since the M6 review. 76 use `[propext, Classical.choice, Quot.sound]`, and 3 use `[propext, Quot.sound]`. The audit passes, and its output matches VALIDATION.md line for line (§9). |
| Build (spec §12.1) | `lake build` succeeds. All 18 source files re-elaborate with no error and no warning (§10). |
| THEOREM_MAP file/line entries | All correct (§11). Two table rows display wrongly because of an unescaped `\|` (M7-2). |

**M7 passes review.** None of the three findings affects a statement or a proof:
- one minor documentation finding;
- one nit;
- one observation for the Leader.

## 2. Findings

| # | Severity | Summary |
|---|---|---|
| M7-1 | Minor (documentation) | THEOREM_MAP does not record that the complexity classification of 5.4 and 5.5(c) are not Lean targets. |
| M7-2 | Nit (documentation) | Two THEOREM_MAP table rows break because a `\|` sits inside a cell, and the D5.3 definitions row does not list `DualRail.succSets`. |
| M7-3 | Observation (Leader) | Three endpoint groups are now *stronger* than the spec, while spec §12.4 asks for statements that are "exactly" the spec items. Recording this as an accepted decision would close the point formally. |

### M7-1. THEOREM_MAP omits two of the parts of Theorem 5 that are not Lean targets

- **What the spec excludes.** spec:347: "Only 5.4a–5.4c are Lean targets"; the complexity classification of 5.4 (spec:336, PSPACE-completeness and polynomial time for nominal systems) is "outside the Lean development". spec:351: 5.5(c) is "Classical; cited, outside the Lean development".
- **What is recorded.**
  - The D5.1 remark (spec:313) is recorded as not a Lean target in note 40 (THEOREM_MAP.md:393–394) and in Robust/Finite.lean:16.
  - 5.5(c) is mentioned only in the module docstring Robust/Nominal.lean:12.
  - The complexity classification of 5.4 is mentioned nowhere in THEOREM_MAP, VALIDATION or the sources.
- **Why it matters.** spec §12.4 asks THEOREM_MAP to record "for every item" what represents it.
- **Recommendation (Prover).** Add a row or a note to THEOREM_MAP's M7 section: "5.4, complexity classification, and 5.5(c): not Lean targets (spec:336, 347, 351)".

### M7-2. Two broken table rows, and one missing definition name

- **Broken table rows.** In GitHub Markdown, a `|` inside backticks still splits a table cell unless it is written `\|`. Two rows contain `|R|` or `|T|` this way:
  - THEOREM_MAP.md:167 (5.5(a) endpoint row: "exact (`m = |R|` is `P.R.card`)") has 7 cells, while its header (line 151) has 5. It displays as "exact (`m = ".
  - THEOREM_MAP.md:462 (auxiliary row `exists_iterate_eq_iterate_succ`: "… for some `i < |T|`") has 5 cells, while its header (line 424) has 3. The rendered table drops its file:line, `Finite.lean:37`.

  The file and line data in the raw text are correct (§11). VALIDATION.md has no such rows.
- **Missing name.** The D5.3 definitions rows (THEOREM_MAP.md:225–226) list `Term`, `Sat`, `Presentation`, `minterm`, `rails`, `enc` and `system`, but not `DualRail.succSets` (Robust/DualRail.lean:65). That definition is the literal `succ` of DR (spec:328). The D5.2 row does list `Counter.succSets`.
- **Recommendation (Prover).** Write `\|R\|` and `\|T\|` (or `#R`, `card T`). Add `DualRail.succSets` (line 65) to the D5.3 row.

### M7-3. Three endpoint groups are stronger than the spec

- **The three groups.** These endpoints state more than the spec item and imply it immediately. Each is labelled "stronger" in THEOREM_MAP:
  - `value_bot_lt_of_nonneg` and `value_bot_lt_of_finite` (2.3 remark; THEOREM_MAP.md:68);
  - `Example1.q_strictMono` (3.6(a); :141);
  - `Nominal.preR_sUnion` (5.4c; :165), which has no nominal hypothesis.
- **The conflict.** Spec §12.4 (spec:492) asks for statements that are "exactly" the spec items, and §12.7 asks that every deviation be resolved or recorded as an accepted decision.
- **Assessment.** In each case the spec's statement follows in one step: specialise `N`, restrict `q` to `N ≥ 1`, or ignore the nominal hypothesis.
- **Recommendation (Leader).** Record one accepted decision in THEOREM_MAP: a statement that is strictly stronger and implies the spec item at once is accepted. List the three cases. Alternatively, ask for literal corollaries.

---

## 3. M7 entries: Lean statement against spec revision 5

**Method.** Each entry's elaborated type was printed with `#check @name`; the two power bounds were printed again with `pp.explicit`. Each was then compared with spec:302–351 and spec:431–433.

### 3.1 Theorems 5.1–5.5 and the D5.3 presentations

| Item (spec line) | Declaration | File:line | Elaborated statement | Verdict |
|---|---|---|---|---|
| 5.1, `RSF_N ⇒ RSF_{N+1}` (333) | `FinRobust.rsf_succ` | Robust/Finite.lean:189 | `∀ P (N) [NeZero N], P.RSF N → P.RSF (N + 1)` | exact |
| 5.1, `(∃ N ≥ 1, RSF_N) ⇔ (X_N)` eventually constant (333) | `FinRobust.rsf_iff_eventuallyConst` | Robust/Finite.lean:193 | `(∃ N, ∃ _ : NeZero N, P.RSF N) ↔ ∃ K, ∀ N, K ≤ N → P.feas N = P.feas K` | exact |
| 5.1, "in that case `N^r_S ≤ 2^n`" (333) | `FinRobust.onset_le_two_pow` | Robust/Finite.lean:211 | `(∃ N, ∃ _ : NeZero N, P.RSF N) → P.onset ≤ 2 ^ Fintype.card X` | exact. `n = \|X\|` is `@Fintype.card X inst`, with the system's own `Fintype` instance (`pp.explicit`); the power is taken in `ℕ∞` |
| 5.2, `X_N = enc(min(N, 2^k − 1))` (334) | `Counter.orbit` | Robust/Counter.lean:269 | `∀ {k} [NeZero k] (N), (Counter.system k).feas N = Counter.enc k (min N (2^k − 1))` | exact, for **every `k ≥ 1` and every `N`** |
| 5.2, `N^r_S(C_k) = 2^k`, `n = 2k`, `N^r_S = 2^{n/2}` (334) | `Counter.onset` | Robust/Counter.lean:279 | `∀ {k} [NeZero k], onset = 2^k ∧ card (Fin k × Bool) = 2k ∧ onset = 2^(card (Fin k × Bool) / 2)` | exact, for every `k ≥ 1` |
| 5.3 (335) | `FinRobust.cpre_iff_monotone` | Robust/Finite.lean:222 | `∀ {X} [Fintype X] [DecidableEq X] (F : Finset X → Finset X), (∃ P : FinRobust X, P.cpre = F) ↔ Monotone F ∧ F ∅ = ∅` | exact |
| 5.4a (337) | `FinRobust.decision_criterion` | Robust/Finite.lean:246 | `((∃ N ≥ 1, RSF N) ↔ RSF (2^n)) ∧ (RSF (2^n) ↔ X_{2^n} = X_{2^n+1})` with `n = Fintype.card X` | exact; the chain of two `⇔` is stated as a conjunction |
| D5.3, presentations (326) | `DualRail.exists_presentation` | Robust/DualRail.lean:119 | `∀ {m} [NeZero m] G, ∃ P : Presentation G, ∀ j, P.pos j = image minterm {b \| G b j = true} ∧ P.neg j = image minterm {b \| G b j = false}` | exact: every `G` has a presentation, namely the one given by the minterms |
| 5.4b, `CPre(enc b) = enc(G b)` (339) | `DualRail.cpre_enc` | Robust/DualRail.lean:152 | `∀ {m G} [NeZero m] (P : Presentation G) b₀ b, (system G P b₀).cpre (enc b) = enc (G b)` | exact, for **every presentation** `P` |
| 5.4b, `X_N = enc(G^N(b₀))` (340) | `DualRail.orbit` | Robust/DualRail.lean:166 | `(system G P b₀).feas N = enc (G^[N] b₀)` for every `P`, `b₀`, `N` | exact |
| 5.4b, `(∃ N ≥ 1, RSF_N) ⇔` orbit eventually constant (341) | `DualRail.rsf_iff` | Robust/DualRail.lean:173 | `(∃ N, ∃ _ : NeZero N, (system G P b₀).RSF N) ↔ ∃ K, ∀ N, K ≤ N → G^[N] b₀ = G^[K] b₀` | exact |
| 5.4c, `Y_{N+1} = Pre_R(Y_N)` (343) | `Nominal.Y_succ` | Robust/Nominal.lean:31 | `P.IsNominal → ∀ N, P.Y (N + 1) = P.preR (P.Y N)` | exact |
| 5.4c, `Pre_R` preserves arbitrary unions (344) | `Nominal.preR_sUnion` | Robust/Nominal.lean:45 | `∀ (𝒴 : Set (Finset X)) (Y : Finset X), ↑Y = ⋃ Z ∈ 𝒴, ↑Z → ↑(P.preR Y) = ⋃ Z ∈ 𝒴, ↑(P.preR Z)` | **stronger**: no nominal hypothesis (note 43; M7-3) |
| 5.4c, `RSF_N ⇔ Y_{N−1} ⊆ Y_N` for `N ≥ 1` (345) | `Nominal.rsf_iff` | Robust/Nominal.lean:61 | `P.IsNominal → ∀ N [NeZero N], P.RSF N ↔ P.Y (N − 1) ⊆ P.Y N` | exact |
| 5.5(a) (349) | `Nominal.onset_le_two_pow` | Robust/Nominal.lean:78 | `P.IsNominal → (∃ N, ∃ _ : NeZero N, P.RSF N) → P.onset ≤ 2 ^ P.R.card` | exact. `m = \|R\|` is `Finset.card P.R`, in `ℕ∞` (`pp.explicit`) |
| 5.5(b) (350) | `Wielandt.onset` | Robust/Nominal.lean:237 | `∀ n (hn : 2 ≤ n), (Wielandt.system n hn).onset = ↑((n − 1)^2 + 1)` | exact, for **every `n ≥ 2`** |

**`preR_sUnion` in detail:**
- "Arbitrary unions" is expressed through a `Finset` `Y` whose coercion is the union of the family `𝒴`.
- Such a `Y` exists for every family, because `X` is finite: every subset of a `Fintype` is `Set.toFinset` of itself. The statement is therefore not vacuous for any family. It includes the empty family, for which `Pre_R(∅) = ∅`.
- The spec places the claim under "for nominal systems" (spec:342). The Lean statement has no `IsNominal` hypothesis, so it implies the spec's claim at once.

### 3.2 Controls C5.1–C5.3

| Control (spec line) | Declaration | Lean conjuncts | Verdict |
|---|---|---|---|
| C5.1 (431): `N^r_S(C_1), N^r_S(C_2), N^r_S(C_3) = 2, 4, 8` | `Controls.C5_1` (Controls.lean:444) | `(Counter.system 1).onset = 2 ∧ (Counter.system 2).onset = 4 ∧ (Counter.system 3).onset = 8` | exact |
| C5.2 (432): `N^r_S(W_2..W_5) = 2, 5, 10, 17` | `Controls.C5_2` (Controls.lean:453) | `(Wielandt.system 2 _).onset = 2 ∧ … 3 … = 5 ∧ … 4 … = 10 ∧ … 5 … = 17` | exact |
| C5.3 (433): nominal 2-cycle `0 → 1 → 0`, `X_f = {0}`: `RSF_N` fails for every `N ≥ 1` | `Controls.C5_3` (Controls.lean:487) | `C53.system.IsNominal ∧ ∀ N [NeZero N], ¬ C53.system.RSF N` | exact. The system (Controls.lean:466, printed) has `succ i = {{if i = 0 then 1 else 0}}` and `Xf = {0}` on `Fin 2`. The first conjunct confirms that it is nominal, as the spec's row says |

**Non-vacuity.**
- C5.1 and C5.2 instantiate `Counter.onset` and `Wielandt.onset`. Those proofs fix the meaning of `feas`, `RSF` and `onset`: a mis-stated definition would make them unprovable.
- C5.3 computes `X_N` directly, by `decide` on the two residues of `N − 1` modulo 2.

### 3.3 The points listed in the task

- **Successor families of `C_k` (D5.2, spec:316–317).** They are literally those of the spec (`Counter.succSets`, Robust/Counter.lean:71, printed):
  - `succ(p_i) = {ps univ} ∪ image (j < i ↦ {(i,true),(j,false)}) ∪ {insert (i,false) (ps {j < i})}`, that is `{{p_0..p_{k−1}}} ∪ {{p_i,q_j} : j<i} ∪ {{q_i,p_0..p_{i−1}}}`.
  - `succ(q_i) = image (j < i ↦ {(i,false),(j,false)}) ∪ image (i < m ↦ insert (m,false) (ps {j ≤ i}))`, that is `{{q_i,q_j} : j<i} ∪ {{p_0..p_i,q_m} : i<m<k}`.

  Here `ps J = {(j,true) : j ∈ J}`, and `m < k` holds automatically because `m : Fin k`. `X_f = enc(0)` and `enc(c) = image (i ↦ (i, testBit c i)) univ`, as in the spec.
- **Successor family of `W_n` (5.5(b), spec:350).** `succ i = if i+1 < n then {{i+1}} else {{0},{1}}` and `Xf = {0}` on `Fin n` (Robust/Nominal.lean:104, printed). `i+1 < n` is `i ≤ n − 2`, and the `else` branch is exactly `i = n − 1`.
- **Ranges.** 5.2 holds for every `k` with `[NeZero k]` and every `N` (both endpoints quantify `N` or need none). 5.5(b) holds for every `n` with `2 ≤ n`.
- **Bounds.** 5.1 and 5.4a use `n = Fintype.card X`; 5.5(a) uses `m = P.R.card`, with `R = ⋃_x ⋃_{S ∈ succ x} S` (Robust/Finite.lean:99).
- **The nominal hypothesis.** The spec has it on all of 5.4c (spec:342) and on 5.5(a) (spec:349).
  - Lean has it on `Y_succ`, `rsf_iff` and `onset_le_two_pow`.
  - Lean omits it on `preR_sUnion`, which makes that statement stronger (§3.1).
  - Lean has it nowhere else: 5.1–5.4b and 5.5(b) carry no `IsNominal` hypothesis, as in the spec. C5.3 states nominality as a proved conjunct, matching its row.
- **5.4b.** It holds for every presentation `P : DualRail.Presentation G`.
  - The structure (Robust/DualRail.lean:37, printed) requires `t.1 ∪ t.2 ≠ ∅` for every term of `Pos_j` (`pos_term`) and of `Neg_j` (`neg_term`), together with the two equivalences `pos_iff` and `neg_iff` of spec:323–324.
  - So "every DNF presentation, with terms that satisfy `A ∪ B ≠ ∅`" is exactly the range of `P`.
  - `G` and `b₀` are arbitrary, and `m ≥ 1` is `[NeZero m]`.
- **Other checks.**
  - No M7 statement carries a hypothesis the spec does not list. The only decidability binder is `[DecidableEq X]` of the spec's own `FinRobust` signature (spec:304; C8).
  - Every endpoint has a docstring with its item number.
  - The names are the defaults of spec §11 (spec:471–478).

## 4. Definitions

| Spec (line) | Declaration | File:line | Verdict (checked with `#print`) |
|---|---|---|---|
| `FinRobust` (303–307) | `FinRobust` | Robust/Finite.lean:25 | matches: `[Fintype X] [DecidableEq X]`, and the fields `succ : X → Finset (Finset X)`, `ne`, `Xf : Finset X` |
| `CPre`, `X_N` (309) | `cpre`, `feas` | Robust/Finite.lean:79, 83 | match: `cpre Y = {x \| ∃ S ∈ succ x, S ⊆ Y}`; `feas N = cpre^[N] Xf` (`feas_zero`, `feas_succ`) |
| `RSF_N` (310) | `RSF` | Robust/Finite.lean:87 | matches: `∀ x, ∀ S ∈ succ x, S ⊆ feas (N−1) → S ⊆ feas N`, under `[NeZero N]` |
| `N^r_S`, `n` (311) | `onset`; `Fintype.card X` | Robust/Finite.lean:91 | `⨅ N, ⨅ _ : NeZero N, ⨅ _ : RSF N, ↑N` in `ℕ∞`, the same encoding as `N_S` (D1.3) |
| nominal, `R`, `m`, `Y_N` (312) | `IsNominal`, `R`, `Y`; `R.card` | Robust/Finite.lean:95, 99, 103 | match: `∀ x, ∀ S ∈ succ x, ∃ y, S = {y}`; `univ.biUnion (fun x => (succ x).biUnion id)`; `feas N ∩ R` |
| `Pre_R` (343) | `preR` | Robust/Finite.lean:107 | matches: `{x ∈ R \| ∃ y, {y} ∈ succ x ∧ y ∈ Z}` |
| D5.2 (315–318) | `Counter.enc`, `ps`, `succSets`, `system` | Robust/Counter.lean:61, 65, 71, 80 | match (§3.3); `system` takes `[NeZero k]` (`k ≥ 1`) |
| D5.3 terms, satisfaction (321) | `DualRail.Term`, `Sat` | Robust/DualRail.lean:27, 31 | `Term m = Finset (Fin m) × Finset (Fin m)`. The condition `A ∪ B ≠ ∅` is moved to `Presentation` (note 42). `Sat` matches |
| D5.3 presentation (322–324) | `DualRail.Presentation` | Robust/DualRail.lean:37 | matches (§3.3) |
| D5.3 DR, `rails`, `enc` (327–330) | `succSets`, `rails`, `enc`, `system` | Robust/DualRail.lean:65, 56, 60, 77 | match: `succ (j,true) = image rails (pos j)`, `succ (j,false) = image rails (neg j)`; `rails (A,B) = image (·,true) A ∪ image (·,false) B`; `enc b = image (l ↦ (l, b l)) univ`; `Xf = enc b₀` |
| minterms (326) | `DualRail.minterm` | Robust/DualRail.lean:52 | `({l \| b l = true}, {l \| b l = false})` |
| `W_n` (350) | `Wielandt.system` | Robust/Nominal.lean:104 | matches (§3.3) |

## 5. Representation notes 40–45

| Note | Change | Equivalence lemma (file:line) | Verdict |
|---|---|---|---|
| 40 | `X_N` as an iterate; `N ≥ 1` as `[NeZero N]`; "some `RSF_N`" as `∃ N, ∃ _ : NeZero N, RSF N`; `N^r_S` as in D1.3; `n = Fintype.card X`; "eventually constant" as `∃ K, ∀ N ≥ K, X_N = X_K`; the D5.1 remark not formalised | `feas_zero`, `feas_succ` (Robust/Finite.lean:115, 117) give the two defining equations of D5.1; `neZero_iff_one_le` (Basic/Properties.lean:28) | ok |
| 41 | `C_k = Counter.system k` with `[NeZero k]`; `enc` as an image | `Counter.mem_enc` (Robust/Counter.lean:99): `s ∈ enc k c ↔ s.2 = c.testBit s.1`, which is the spec's set-builder form | ok |
| 42 | `m ≥ 1` as `[NeZero m]`; `A ∪ B ≠ ∅` as fields of `Presentation` rather than of `Term`; `exists_presentation`; `DR = system G P b₀`; orbit `G^[N] b₀` | none needed: in the spec, terms occur only inside presentations, so moving the condition from the type of terms to the presentation gives the same objects. `DualRail.mem_enc` (:89) and `rails_subset_enc` (:97: `rails t ⊆ enc b ↔ Sat b t`) link the encodings | ok |
| 43 | "`Pre_R` preserves arbitrary unions" through a `Finset` `Y` with `↑Y = ⋃ 𝒴`; stated for every system | none needed: such a `Y` exists for every family (`X` finite). The statement implies the spec's | ok, **stronger** (M7-3) |
| 44 | `W_n = Wielandt.system n hn`; `i ≤ n − 2` as `i + 1 < n`; the value `(n−1)² + 1` cast to `ℕ∞` | none needed: literal | ok |
| 45 | the controls; C5.3 states nominality and decides the two residues | none needed | ok |

## 6. Parts of Theorem 5 left out

The reviewer compared Theorem 5 item by item (spec:300–351) with the declarations. Everything is formalised except the following three parts, which are exactly the ones the spec excludes:

| Part | Spec | Status |
|---|---|---|
| D5.1 remark (link with Theorem 4) | spec:313, "Remark (not a Lean target)" | not formalised; recorded in note 40 (THEOREM_MAP.md:393–394) and in Robust/Finite.lean:16 |
| 5.4, complexity classification (PSPACE-completeness; polynomial time for nominal systems) | spec:336, 347: "Only 5.4a–5.4c are Lean targets" | not formalised; **not recorded** in THEOREM_MAP (M7-1) |
| 5.5(c), the bound `(n−1)² + 2` | spec:351, "cited, outside the Lean development" | not formalised; recorded only in Robust/Nominal.lean:12 (M7-1) |

Everything else is formalised:
- D5.1: structure, `CPre`, `X_N`, `RSF_N`, `N^r_S`, `n`, nominal systems, `R`, `m`, `Y_N`.
- D5.2: states, `enc`, both successor families, `X_f`.
- D5.3: terms, satisfaction, presentations, the minterm claim, `rails`, `enc`, `DR`.
- 5.1 (three parts), 5.2 (including `n = 2k` and `2^{n/2}`), 5.3, 5.4a, 5.4b (three parts), 5.4c (three parts), 5.5(a), 5.5(b).
- C5.1–C5.3.

## 7. Fixes for M6-1 and M6-2 of `docs/REVIEW_M6.md`

| Finding | Recommendation | What was done (file:line) | Verdict |
|---|---|---|---|
| M6-1 | cite revision 5; reword the 1.4(iii) placement as done; update the note 36 quotation and CLAUDE.md's M7 row | Revision 5 is cited at THEOREM_MAP.md:3, 9; VALIDATION.md:4, 75, 457, 476; CLAUDE.md:45, 50; README.md:50; Controls.lean:15. The 1.4(iii) row (THEOREM_MAP.md:133: "module Ladder/Realisation, as in spec revision 5"), note 34 (:352–356) and the M5-3 resolution (:514–515) describe the placement as made by revision 5. Note 36 (:368–370) quotes the revision 5 wording. CLAUDE.md:62 includes "presentations of D5.3". The remaining mentions of revision 4 (Audit.lean:66, 68; THEOREM_MAP.md:472, 491, 496, 505) are historical and correct | **done** |
| M6-2 | label `q_strictMono` "stronger" | THEOREM_MAP.md:141: "stronger (also `q_0 < q_1`; note 37)" | **done** |
| (§11 of that review) | link the M6 review and update the M6 status | THEOREM_MAP.md:517–523, CLAUDE.md:61, VALIDATION.md:11 | **done** |

Every finding of the earlier reviews is recorded with its resolution in THEOREM_MAP.md:475–523, as spec §12.7 requires.

### 7.1 Endpoint list and counts

| Source | Endpoints | Supporting | Total |
|---|---|---|---|
| `scripts/Audit.lean`, live run | 104 | 251 | 355 |
| VALIDATION.md:73–80 and :450 | 104 | 251 | 355 |
| THEOREM_MAP endpoint tables | 104 names, identical to `auditEndpoints` | — | — |

**Comparison with spec §11.** The 104 audited endpoints are:
- the 89 §11 names of M1–M7;
- the three declarations for the remarks of 2.3 and 3.2;
- the 12 controls proved so far.

The §11 names that are not audited are exactly the M8 items (`CT.*`, `Rot.*`).

**Axiom breakdown.** The live run has 331 declarations with `[propext, Classical.choice, Quot.sound]`, 6 with `[propext, Quot.sound]`, 2 with `[propext]`, and 16 with none. The six are the four edge `Finset`s, `Counter.testBit_succ_eq` and `DualRail.Term`. VALIDATION.md:85–90 gives the same numbers and the same declarations.

**Arithmetic.** Since the M6 review:
- +19 endpoints.
- +45 supporting declarations: 79 new, minus 19 endpoints, minus 15 not listed.
- That gives 291 + 64 = 355.

**Declarations not in the audit list.** 15 of the 79 new declarations are not listed, for example `FinRobust.mem_cpre`, `Counter.ps`, `DualRail.succSets` and `Wielandt.exists_pred`.
- THEOREM_MAP cites none of them by name: line 224 names `Counter.succSets`, which is audited. So the principle agreed under M3-1 holds.
- All 15 are clean (§9).

## 8. No gaps (spec §12.2)

Run from the project root:

```
grep -rnwE "sorry|admit|native_decide|implemented_by|unsafe|axiom" LeanMPCTheorems LeanMPCTheorems.lean scripts
grep -rniE "sorry|admit|native|implemented_by|unsafe|axiom" LeanMPCTheorems LeanMPCTheorems.lean
grep -rnE "\bopaque\b|@\[extern|\bextern\b|set_option|\bmacro\b|\belab\b|\bsyntax\b|debug\.|skipKernel|ofReduceBool|trustCompiler|partial def|@\[csimp|run_tac" LeanMPCTheorems LeanMPCTheorems.lean scripts
```

**Results.**
- The first search matches only the doc comment and message strings of `scripts/Audit.lean` (lines 7, 222, 223). None of these is a declaration.
- The second and third searches find nothing.
- **Decidability.** The new Robust modules declare no instance. Their only decidability binder is `[DecidableEq X]` of `FinRobust`, which the spec's D5.1 signature prescribes. The `decide_eq_true` / `decide_eq_false` hits in Robust/Counter.lean are Mathlib lemma names, not the tactic. The one `classical` (Robust/Counter.lean:297) is a tactic inside a proof.
- **`decide`.** The C5.3 proof uses `decide` twice (Controls.lean:476, 490) on computable `Finset` iterates over `Fin 2`, which spec §10 permits.

## 9. Axioms (spec §12.3) and M1–M6 regression

**Project audit.**
- `lake env lean scripts/Audit.lean` exits with code 0 and ends with `axiom audit passed: 104 endpoints and 251 supporting declarations use only propext, Classical.choice, Quot.sound`.
- All 355 `ok` lines and the final line are identical to the output recorded in VALIDATION.md:95–450.

**M1–M6 regression.** The five earlier scratch files (`ReviewAxioms`, `ReviewM3`, `ReviewM4`, `ReviewM5`, `ReviewM6`) were run again. All five outputs are byte-identical to the earlier runs. So none of the M1–M6 statements checked before has changed, and neither have their axioms or the printed definitions.

**Independent `#print axioms`.** These are the 79 declarations added since the M6 review: 29 in Robust/Finite.lean, 15 in Robust/Counter.lean, 17 in Robust/DualRail.lean, 12 in Robust/Nominal.lean, and 6 in Controls.lean. No instances were added. All use only permitted axioms.

```
'MPC.FinRobust' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.exists_iterate_eq_iterate_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.cpre' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.feas' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.RSF' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.onset' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.IsNominal' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.R' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.Y' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.preR' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.mem_cpre' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.feas_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.feas_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.cpre_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.cpre_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.mem_R' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.onset_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.le_onset' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.rsf_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.feas_subset_succ_of_rsf' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.feas_subset_add' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.feas_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.eventuallyConst_of_rsf' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.rsf_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.rsf_iff_eventuallyConst' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.exists_feas_eq_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.onset_le_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.cpre_iff_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.FinRobust.decision_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Counter.testBit_succ_eq' depends on axioms: [propext, Quot.sound]
'MPC.Counter.enc' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Counter.ps' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Counter.succSets' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Counter.system' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Counter.mem_enc' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Counter.ps_subset_enc' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Counter.pair_subset_enc' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Counter.exists_succ_true' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Counter.exists_succ_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Counter.all_ones_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Counter.fin_forall_lt_iff' depends on axioms: [propext, Quot.sound]
'MPC.Counter.cpre_enc' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Counter.orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Counter.onset' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.DualRail.Term' depends on axioms: [propext, Quot.sound]
'MPC.DualRail.Sat' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.DualRail.Presentation' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.DualRail.minterm' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.DualRail.rails' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.DualRail.enc' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.DualRail.succSets' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.DualRail.rails_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.DualRail.system' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.DualRail.mem_enc' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.DualRail.rails_subset_enc' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.DualRail.enc_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.DualRail.sat_minterm' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.DualRail.exists_presentation' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.DualRail.cpre_enc' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.DualRail.orbit' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.DualRail.rsf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Nominal.Y_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Nominal.preR_sUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Nominal.rsf_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Nominal.onset_le_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Wielandt.system' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Wielandt.mem_semigroup_of_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Wielandt.not_mem_semigroup' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Wielandt.mem_cpre' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Wielandt.mem_feas' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Wielandt.exists_pred' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Wielandt.not_rsf' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Wielandt.onset' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C5_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C5_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C53.system' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C53.feas_add_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C53.feas_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
'MPC.Controls.C5_3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 10. Build (spec §12.1)

- `lake build`: `Build completed successfully (4184 jobs)`. The build was already up to date, and no warning was replayed.
- Fresh elaboration of each source file with `lake env lean <file>`: exit code 0 and no messages for all 18 files:
  - the 17 modules under `LeanMPCTheorems/`, including the new `Robust/Finite.lean`, `Robust/Counter.lean`, `Robust/DualRail.lean` and `Robust/Nominal.lean`;
  - `LeanMPCTheorems.lean`.
- The reviewer did not delete build outputs, so no clean rebuild was made. VALIDATION.md:32–56 records the Prover's clean rebuild.

## 11. File/line entries of THEOREM_MAP

- **Tables.** A script compared every file/line entry with the declaration lines in the sources: 359 entries in the endpoint, definition and auxiliary-lemma tables, including the line numbers in parentheses.
  - All entries are correct.
  - Eleven names the script flagged are notation in text columns, not declarations: `U`, `N`, `s` (line 68), `P_g` (91), `z` (118), `IsNominal` (171, in the note of C5.3), `Y_N`, `Pre_R` (223), and `v_d`, `w`, `r` (232). The declarations on those rows matched.
- **Controls.lean.** Its declarations moved again because of new imports. Every Controls entry was checked by grep against the new lines:
  - C3_1 30, C4_1 165, C4_2 198, C1_1 222, C1_2 281, C1_3 347, C1_4 387, C2_1 398, C3_2 422, C5_1 444, C5_2 453, C5_3 487;
  - ER 74 (67), ER2 185 (180), C53.system 466;
  - C12/C13/C14 at 266 (256, 260), 316 (306, 310), 373 (363, 367);
  - the auxiliary rows at 54, 96, 103, 124, 145 and 245, 273, 332, 379.

  All are correct.
- **Prose references.** The references in notes 1–45 were checked, including the new Finite.lean:115, 117 (note 40), Counter.lean:99, 25, 191 (note 41) and Nominal.lean:162, 116, 127 (note 44). All are correct.

## 12. Requested actions

The task instructions said not to edit existing files, so the actions below are left to the owners named.

| Owner | Action | Finding |
|---|---|---|
| Prover | Record in THEOREM_MAP that the complexity classification of 5.4 and 5.5(c) are not Lean targets (spec:336, 347, 351). | M7-1 |
| Prover | Escape the pipes at THEOREM_MAP.md:167 and :462 (`\|R\|`, `\|T\|`), and add `DualRail.succSets` (DualRail.lean:65) to the D5.3 definitions row (:225–226). | M7-2 |
| Leader | Record an accepted decision for statements that are strictly stronger than the spec: the 2.3 remark lemmas, `q_strictMono` and `preR_sUnion`. Alternatively, ask for literal corollaries. | M7-3 |
| Prover | Link this file from THEOREM_MAP's reviewer record (line 525, "M7: awaiting review"), and update the M7 status at THEOREM_MAP.md:19, VALIDATION.md:11 and CLAUDE.md:62. | — |
