# Final review after the M9 fixes (spec revision 7)

Reviewer report (spec §13, role *Reviewer*), 2026-12-10.

**Scope.**
1. Were the findings M9-1 to M9-6 of `docs/REVIEW_M9.md` resolved as recommended? This includes re-running my negative tests on the coverage check (B, C, D) and on `check_items.py` (I), plus further tests.
2. README.md, read again as an outside reader.
3. The companion documents `MPC_Six_Theorems_Statements.md` and `MPC_Six_Theorems_with_Proofs.md`: do their statements agree with spec revision 7 and with the Lean statements, and is what they say about the Lean development accurate?
4. A re-run of the audit, both checks and all earlier scratch files, to confirm that no statement changed.

**Reference.** `MPC_Six_Theorems_Lean_Spec.md`, "Version 2026-12-10, revision 7" (spec:3): 527 lines, 38 619 bytes. "spec:N" refers to revision 7. Lean file paths are relative to `LeanMPCTheorems/`.
- Compared with revision 6 (a byte diff against the copy kept from the M9 review), revision 7 changes three lines: the version line, a new changelog line (spec:9), and 5.5(c) (spec:353), which now assumes `N^r_S < ∞`.
- 5.5(c) is not a Lean target, so no Lean target changed.
- Every spec line after line 8 moved down by one, so line numbers of revision 6 cited in REVIEW_M9 are one lower than here.

**What changed since REVIEW_M9.** A diff against the reviewed state shows:
- **Lean:** `Controls.lean:16`, the module docstring ("revision 6" → "revision 7"); nothing else.
- **Scripts:** `scripts/Audit.lean` (its second check is rewritten), `scripts/check_items.py` (rewritten), and the new `scripts/map_allowlist.txt`.
- **Docs:** `docs/THEOREM_MAP.md`, `docs/VALIDATION.md`, `README.md` and `CLAUDE.md`.
- **New files at the root:** the two companion documents and `1.zip`.

The library's declaration list is byte-identical to the one taken at M8.

**Constraints.** The reviewer changed no existing file of the repository.
- Lean checks ran from scratch files outside the repository (`#check`, `#print`, `#print axioms`, read-only `run_cmd`).
- The negative tests ran in the reviewer's scratch copy of the repository. That copy was first updated to the current state and rebuilt. Each test changed one file of the copy and restored it, and a byte comparison at the end confirmed the restore.

---

## 1. Verdict

| Check | Result |
|---|---|
| M9-1 to M9-6 (item 1) | **All six resolved as recommended** (§3.1). |
| Coverage check of `Audit.lean` (item 1) | My earlier gaps B, C and D now fail, as they should, and so do six further tests. It passes only for a name written in plain text outside any code span, which it does not read by design. THEOREM_MAP contains no such name (§3.2). |
| `check_items.py` (item 1) | Test I now fails as it should, and so do five further tests. Two portability nits: Python ≥ 3.12 warns about `"\|"`, and on Windows a failure message with non-ASCII characters crashes when output is redirected, although the exit code stays non-zero (**N-1**) (§3.3). |
| README.md (item 2) | Accurate, with nothing overstated. One omission: it mentions two false statements of early spec revisions, but amendment A-3 (revision 7) makes three (**F-3**) (§4). |
| Companion documents (item 3) | Every statement agrees with spec revision 7 and with the Lean endpoints, in the same or an equivalent formulation (§5). Their notes on the Lean development are accurate except that they omit two formulation differences: Example 1 in the paper's form, and Theorem 1.1 in `ρ` form (**F-1**). `MPC_Six_Theorems_with_Proofs.md` states three items less precisely than the spec; one of them, 2.3 without `ε_k > 0`, is false for `ε_k = 0` (**F-2**). |
| No statement changed (item 4) | The audit passes, both checks pass, and the 442 axiom lines are identical to the M9 run. All 11 earlier scratch files (`ReviewAxioms`, `ReviewM3` … `ReviewM9e`) give byte-identical output: all elaborated types, all definitions and the axioms of all 1 307 library constants are unchanged (§6). |
| §12 criteria | 1–6 are met. 7 is met for M1–M9; the findings of this file still need a resolution or acceptance recorded (§7). |

**Final verdict (details in §9).** The project meets every criterion of spec §12 in substance. The six findings of this file are about documents only (the companion documents, README, THEOREM_MAP headings, script portability, and a stray archive). None touches a Lean statement, definition, proof, the audit or the controls. Criterion 12.7 is formally complete once THEOREM_MAP records how each of them was resolved or accepted.

## 2. Findings

| # | Severity | Summary |
|---|---|---|
| F-1 | Minor (companion documents) | The "Lean" notes of both companion documents omit two formulation differences: Example 1 is stated as in the LeanMPC paper (`U = [0,1/4]`, `Z = X × U`), and Theorem 1.1 in `ρ` form. |
| F-2 | Minor (companion document) | `MPC_Six_Theorems_with_Proofs.md` drops the requirement `ε_k > 0` of b-warm ε-sequences, which makes its existence item (2.3) false for `ε_k = 0`. Two further items are less precise than the spec. |
| F-3 | Minor (README) | README.md:147–149 mentions only the two amendments of revision 2, not A-3 of revision 7. |
| N-1 | Nit (script portability) | `check_items.py` uses the invalid escape `"\|"`, and it crashes when printing a non-ASCII failure message to redirected output on Windows. |
| N-2 | Nit (THEOREM_MAP wording) | The amendments table header still says "(revision 2)", and the coverage section claims "every sentence", although a few descriptive phrases are not listed. |
| N-3 | Nit (repository hygiene) | `1.zip` at the root is a stale snapshot of the repository. |

**Reviewer's own miss.** Amendment A-3 (THEOREM_MAP.md:35) corrects a spec statement that was false in revision 6: 5.5(c) without `N^r_S < ∞`. REVIEW_M9 §4.4 checked 5.5(c) only as a correctly listed non-target and did not notice that its text was false for nominal systems with `N^r_S = ∞`. The nominal 2-cycle of C5.3 is such a system, as A-3 records. The Prover found the error through the companion documents.

### F-1. The companion documents' Lean notes omit two formulation differences

- **Where.** `MPC_Six_Theorems_Statements.md:6` says "Every theorem and lemma in this document is proved in Lean 4 … except two parts of Theorem 5". `MPC_Six_Theorems_with_Proofs.md:9` says "Theorems 1–6 and Lemmas 0, 1.1, 4.0 and 6.0 are formalized and machine-checked in Lean 4". Both name one formulation difference, the rotation example of D6.4 (ℂ and the explicit flow formula). Two more are not named:
  - **Example 1 (3.6).** Statements.md:127 and with_Proofs.md:252 state Example 1 as the LeanMPC paper does, with `U = [0,1/4]` and `Z = X × U`. The spec (spec:245) and the Lean statements (`Example1.problem`) use `U = ℝ` and `Z = {(x,u) : 0 ≤ u ≤ 1/4}`. The spec marks the identification of the two as "Remark, not a Lean target". The two forms have the same admissible plans, so every claim carries over, but the Lean statements are about the spec's form.
  - **Theorem 1.1.** Statements.md:70, 83 and with_Proofs.md:68, 86 state Theorem 1.1 for `ρ = β − 1`, with admissibility `ρ_a < ∞ ⇒ ρ_{a+1} ≤ max(ρ_a − 1, −1)`. Lean proves the `β` form of spec D1.2 (`profile_admissible`, `ofProfile_profileOf`, `profileOf_ofProfile`). The translation is THEOREM_MAP note 11 (`rhoOf_add_one`, `rhoOf_injective`, `rhoOf_eq_neg_one_iff`) plus a short arithmetic step that is not a Lean lemma:
    - `β_{a+1} ≤ β_a − 1` in `ℕ∞` ⇔ `ρ_{a+1} ≤ max(ρ_a − 1, −1)`;
    - `N − a ≥ β_a` ⇔ `N − a > ρ_a`.

    The reviewer checked both by hand; they are correct.
- **Recommendation.** Add one sentence to each note. For example: "Example 1 is formalized in the spec's form (`U = ℝ`, `Z = {0 ≤ u ≤ 1/4}`), which has the same admissible plans; Theorem 1.1 is formalized for `β = ρ + 1`, as in the spec (THEOREM_MAP note 11)."

### F-2. `MPC_Six_Theorems_with_Proofs.md` states three items less precisely than the spec

- **`ε_k > 0` in Theorem 2.** with_Proofs.md:172 defines b-warm ε-sequences without the requirement "every `ε_k > 0`" of spec D2 (spec:204), and nothing else in the document imposes it. (Statements.md has it through its convention C5, Statements.md:18; Theorem 4 of with_Proofs.md states it, :333.)
  - Without it, item 3 (with_Proofs.md:178, existence of b-warm ε-sequences) is false for `ε_k = 0` whenever the infimum `B_b` is not attained.
  - The proof (:197, "an ε_k-optimal q exists") uses `ε_k > 0`, and so does Lean (`IsWarmSeq` begins with `∀ k, 0 < ε k`; `warm_exists` assumes it).
  - **Recommendation:** add "with every ε_k > 0" at :172.
- **Scope of "Assume RS_N" in Theorem 4(4)** (with_Proofs.md:333–336). "Assume RS_N" stands before all three bullets. So the bound of the second bullet, which spec 4.4(ii) and `Robust.closedLoop_bound` state without `RS_N`, is given only under `RS_N`, a weaker statement. The third bullet ("Conversely, if RS_N fails") then contradicts the assumption.
  - **Recommendation:** attach "Assume RS_N" to the first bullet only.
- **Informal sentences in Theorem 6(5)** (with_Proofs.md:551). After the formal statement, the item continues with "In particular, terminal conditions that hold for every duration (classical continuous-time terminal conditions) give SH(T,δ) for every δ ∈ (0,T]" and "The paradox therefore requires …". These sentences have no formal counterpart. The status note (:9) excludes only the "Reading" remarks and the comparisons from the formalized content.
  - **Recommendation:** move them under a "Reading" heading.

### F-3. README.md does not mention the third amendment

- README.md:147–149: "Two statements of an early spec revision were false in a degenerate case (`X` nonempty and `U` empty). The spec was amended, and the counterexamples remain in the code."
- Since revision 7 there is a third amendment, A-3 (THEOREM_MAP.md:35). The revision 6 text of 5.5(c) was false for nominal systems with `N^r_S = ∞`, and the counterexample `Controls.C5_3` is in the code.
- **Recommendation:** "Three statements of earlier spec revisions were false: two in a degenerate case (`X` nonempty, `U` empty; revision 2), and the cited bound 5.5(c) without `N^r_S < ∞` (revision 7). The counterexamples are in the code (THEOREM_MAP, "Spec amendments")."
- Also add `docs/REVIEW_M9_FINAL.md` to the list at README.md:109.

### N-1. `check_items.py`: two portability problems

- **Invalid escape.** scripts/check_items.py:170–171 write `"\|"` in normal string literals. Python 3.14 (`py -3.14 scripts/check_items.py`) prints `SyntaxWarning: "\|" is an invalid escape sequence` twice, then passes. Under `-W error` it is a `SyntaxError`, and future versions will reject it.
  - **Fix:** use `r"\|"`.
- **Encoding of failure messages.** On Windows with output redirected to a file or a pipe, the standard output encoding is cp1252. A failure message that contains `⇔`, `≤` or `κ` then crashes with `UnicodeEncodeError` (tests I, J and Q, §3.3).
  - The exit code stays non-zero (1, or 120), so the check still fails. But the diagnostic is lost.
  - `python -X utf8 scripts/check_items.py` prints it correctly: `missing endpoint row: 4.2, deterministic case: \`RS_N ⇔ S_N(P_g)\``.
  - **Fix:** `sys.stdout.reconfigure(encoding="utf-8")` at the top of the script.

### N-2. Two wordings in THEOREM_MAP

- **Amendments table header.** THEOREM_MAP.md:31 reads "Spec item (revision 2)", but the table now also holds A-3 (revision 7). Write "Spec item (revision amended)".
- **"Every sentence."** THEOREM_MAP.md:539 says that "every sentence of spec revision 7 that states or describes mathematics" is placed in one of three groups. Group 3(b) lists the naming sentence of D0.6, but not these comparable descriptive phrases:
  - "Definition 1 of the LeanMPC paper" (spec:129);
  - "Example 1 of the LeanMPC paper" (spec:245);
  - "LeanMPC paper §9.5" (spec:425);
  - the rail names "bit i is 1" and "bit i is 0" (spec:317).

  Either add them to 3(b) (and to `check_items.py`), or write "every claim" instead of "every sentence". No claim is missing.

### N-3. `1.zip` at the repository root

- `1.zip` (220 810 bytes, dated 2026-12-10 01:03) holds 47 entries. It is a snapshot of the repository from before the M9 fixes: an `Audit.lean` of 18 716 bytes and a `check_items.py` of 1 799 bytes (the M9-reviewed versions), no `REVIEW_M9.md`, and no companion documents.
- It is not in the layout of spec §2, README does not mention it, and `.gitignore` does not exclude it.
- **Recommendation:** an outside reader could take its stale sources for the project's. Remove it, or add it to `.gitignore`, unless it is meant as a release artefact.

## 3. Item 1: the fixes for M9-1 to M9-6

### 3.1 Resolutions

| Finding | Recommendation of REVIEW_M9 | What was done (file:line) | Verdict |
|---|---|---|---|
| M9-1 | label `gamma_attained_of_finite` "stronger" with its step; add it to note 46; fix README's count | THEOREM_MAP.md:77: "stronger: for every `y`, not only `y ∈ S ∩ R`; step: specialise `y` to the elements of `S ∩ R` (note 46)". Note 46 (:449–459): "Five declarations in four groups", with the new group and the step `fun y _ => gamma_attained_of_finite P S y`. README.md:150: "Five endpoints, in four groups". The step type-checks against the item (`ReviewM9e.lean`: `∀ y ∈ S ∩ P.R, P.Gamma S y ≠ ∅ → MPC.InfAttained (P.Gamma S y)`). | **resolved** |
| M9-2 | README: state what is and is not proved in Lean; sampling paradox; hypotheses of 2.2–2.3; "all definitions of D0–D6"; Python 3 | README.md:3 drops "complete"; :11–22 list the parts that are not Lean targets; :48–52 give the paradox exactly (`SH(T,1)` holds and `SH(T,1/2)` fails for `1 ≤ T < T_c`, by 6.4(a) with `m = 1` and the "in particular" of 6.4(b)); :36–37 "Under the hypotheses of 2.2 and 2.3"; :83 "all definitions of D0–D6"; :59 "Python 3" | **resolved** |
| M9-3 | place the four sentences in the coverage section | THEOREM_MAP.md:556 (D1.2 truncation; `0 − 1 = 0` is Mathlib's `zero_tsub`) and :558 (Lemma 1.1(5) "i.e.", recorded as a standard fact with a correct argument) in group 2; :585 ("(a closed sector)") and :586 (§10 reference values) in group 3(b). Both are listed in `check_items.py` (:146, :148, :162, :163). | **resolved** |
| M9-4 | parse code spans over the whole file, read names inside longer spans, fail on unresolved `MPC.` names | scripts/Audit.lean:260–386. `codeSpans` implements Markdown code spans (a run of `k` backticks closed by the next run of exactly `k`; spans may cross lines; an unclosed run fails). `spanWords` reads every identifier-like word. Every word must name a library declaration (which must be audited) or be in `scripts/map_allowlist.txt`; `MPC.`-qualified words can never be allowlisted. | **resolved** (tests in §3.2) |
| M9-5 | extend `check_items.py` to the coverage tables, or state its scope | scripts/check_items.py:18–164 now hold the full multiset of row labels of the endpoint tables (112 rows, 111 distinct: `1.4(iii)` has a row in the M4 and in the M5 table) and of the three coverage tables (22 rows). It fails on any missing or unexpected row. | **resolved** (tests in §3.3; N-1) |
| M9-6 | reword the M8-3 resolution | THEOREM_MAP.md:659–660: "README's endpoint summary table, with the stale Controls row, was removed …" | **resolved** |

THEOREM_MAP.md:662–677 records all six resolutions and links REVIEW_M9.

**The allowlist** (`scripts/map_allowlist.txt`, 270 entries) holds four kinds of word:
- Lean and Mathlib names;
- keywords;
- namespaces, constructors and fields of audited declarations, and dot-notation expressions over audited declarations (for example `E1.problem.Rep`, `π.firstInput`);
- file names and the spec's notation.

A word is first resolved against the library, and only an unresolved word is looked up in the allowlist. So an allowlisted word cannot hide an unaudited declaration of the same name.

### 3.2 Negative tests of the coverage check

| Test | Change in the copy | Result | Before M9-4 |
|---|---|---|---|
| A | THEOREM_MAP names an unaudited declaration: `` `MPC.Rot.nil` `` | `map check FAILED: 1 declarations named in THEOREM_MAP are not audited: MPC.Rot.nil`; exit 1 | failed |
| **B** | a non-existent qualified name: `` `MPC.Rot.sh_nat_typo` `` | `map check FAILED: 1 names in THEOREM_MAP are neither library declarations nor in scripts/map_allowlist.txt: MPC.Rot.sh_nat_typo`; exit 1 | passed |
| B2 | a non-existent unqualified name: `` `sh_nat_typo` `` | fails in the same way; exit 1 | passed |
| **C** | an unaudited name inside a longer span: `` `Rot.nil hε` `` | `… not audited: MPC.Rot.nil`; exit 1 | passed |
| **D** | `` `MPC.Rot.nil` `` after a span that crosses a line break | `… not audited: MPC.Rot.nil`; exit 1 | passed |
| D2 | an unaudited name inside a span that crosses a line break | `… not audited: MPC.Rot.nil`; exit 1 | passed |
| K | a single unclosed backtick | `map check FAILED: unclosed backtick run at offset 58401`; exit 1 | — |
| L | a double-backtick span with a backticked name inside: ``` `` `Rot.nil` `` ``` | `… not audited: MPC.Rot.nil`; exit 1 | — |
| N | a notation word that is not in the allowlist: `` `X_ff` `` | `… neither library declarations nor in scripts/map_allowlist.txt: X_ff`; exit 1 | passed |
| M | an unaudited name in plain text, outside any code span: `MPC.Rot.nil` | passes; exit 0 | passed |
| E | `MPC.Rot.sh_nat` listed twice in a copy of `Audit.lean` | `map check FAILED: the audit lists contain duplicates (443 entries, 442 distinct)`; exit 1 | failed |
| F | `MPC.DualRail.succSets` removed from a copy of `Audit.lean` | `… not audited: MPC.DualRail.succSets`; exit 1 | failed |
| G | an endpoint `MPC.bogusReviewerTest : (1 : Nat) = 2 := sorry` added to a copy of `Audit.lean` | `axiom audit FAILED: MPC.bogusReviewerTest: forbidden axioms [sorryAx]`; exit 1 | failed |

- **Test M** passes by design: the check reads code spans, as README.md:87–91 and VALIDATION.md:145–156 say.
- **Names in plain text.** A scan of THEOREM_MAP with all code spans removed finds no word that is a library declaration name (with an underscore) or starts with `MPC.`. So the convention that declarations are written in code spans holds throughout.
- **VALIDATION.** These results agree with the Prover's own record of tests A–K (VALIDATION.md:628–644).

### 3.3 Negative tests of `check_items.py`

| Test | Change in the copy | Result | Before M9-5 |
|---|---|---|---|
| H | the only row of 6.4(c) deleted | `item check FAILED: missing endpoint row: 6.4(c)`; exit 1 | failed |
| **I** | the row "4.2, deterministic case: `RS_N ⇔ S_N(P_g)`" deleted (two other 4.2 rows remain) | fails. With redirected output the message crashes (`UnicodeEncodeError`, exit 120). With `-X utf8`: `missing endpoint row: 4.2, deterministic case: \`RS_N ⇔ S_N(P_g)\``, exit 1 | passed |
| J | the D0.8 row of the coverage tables deleted | fails (exit 1; message lost as in I) | passed |
| O | an extra endpoint row `6.6` inserted | `item check FAILED: unexpected endpoint row: 6.6`; exit 1 | — |
| P | a row label changed from `6.5` to `6.5bis` | `missing endpoint row: 6.5` and `unexpected endpoint row: 6.5bis`; exit 1 | — |
| Q | the 5.5(c) coverage row reverted to its revision 6 text (without `N^r_S < ∞`) | fails (exit 1; message lost as in I) | — |

**Is the list complete?**
- The script compares THEOREM_MAP with its own fixed list; it does not read the spec. So I compared the list with spec revision 7 directly. `ENDPOINT_ROWS` contains a row for every item and sub-part of Lemma 0, Lemma 1.1 and Theorems 1–6, the claims of D0.2, D3, D4 and D5.3, the 5.4 non-target row, and the 13 controls. `COVERAGE_ROWS` contains the 11 claims inside definitions, the 5 parts the spec marks as outside the Lean development, and the 6 explanatory or informative sentences.
- Apart from the descriptive phrases of N-2, no item or claim of the spec is missing.

## 4. Item 2: README.md as an outside reader

| README | Claim | Verdict |
|---|---|---|
| :3–9 | a Lean formalization of six theorems; spec revision 7; two companion documents | accurate |
| :11–19 | "Every Lean target of spec revision 7 is proved in Lean, with no `sorry`, using only Lean's three standard axioms". The parts that are not Lean targets: the 5.4 complexity classification ("proved on paper" in the with-proofs document, §5), 5.5(c) with `N^r_S < ∞` (cited), and the remarks of 3.6, D5.1 and D6.4 | accurate: §6, §7; with_Proofs.md:439–474 contains the membership proof, the hardness reduction (Lemmas 5.1, 5.2) and the polynomial nominal algorithm. The reviewer read it and found no gap, but that is a paper-level reading, not a verification. |
| :21–22 | THEOREM_MAP lists these parts with the spec's reasons | accurate (THEOREM_MAP.md:566–574) |
| :26–28 | setting, `EReal` values, `ℕ∞` onsets and profiles | accurate |
| :30–47 | Theorems 1–5 | accurate. The hypotheses of 2.2–2.3 and the conditional onset bounds (`2^n`, `2^m` "if `RSF_N` holds for some `N`") are now stated. |
| :48–52 | sampling paradox: `SH(T,1)` holds and `SH(T,1/2)` fails for `1 ≤ T < T_c` | accurate (6.4(a) with `m = 1`; 6.4(b) "in particular"; either cost) |
| :56–61 | toolchain, including Python 3 | accurate (N-1 concerns Python ≥ 3.12 and Windows output encoding) |
| :63–72 | building | accurate; verified in REVIEW_M9 §5. The copy was rebuilt after this round's sync (§6). |
| :81–98 | the three checks and the forbidden constructs | accurate (§3, §6) |
| :100–110 | documents | accurate; add `docs/REVIEW_M9_FINAL.md` to :109 |
| :112–137 | layout | accurate |
| :139–149 | reading the Lean statements; "Two statements of an early spec revision were false …" | **omits amendment A-3 of revision 7 (F-3)** |
| :150–151 | five endpoints in four groups are slightly stronger; note 46 names the steps | accurate |

## 5. Item 3: the companion documents

### 5.1 Statements against spec revision 7 and the Lean endpoints

Both documents were read in full and compared item by item with spec §3–§10 and with the elaborated Lean types reviewed in REVIEW_M9 §3. The table lists every difference. Every item not listed agrees in substance.

| Item | `MPC_Six_Theorems_Statements.md` | `MPC_Six_Theorems_with_Proofs.md` | Relation to spec and Lean |
|---|---|---|---|
| Definition labels | its own labels (D0.3 = spec D0.4, …, D5.3 = decision problems), as its line 3 says | §0 has no D-labels | declared, harmless |
| D0.2, Lemma 0(a) | explicit form as the definition; splitting at `k ≤ N` (:31–34, :54) | the same (:37–40, :52) | equivalent: the spec's recursive definitions with the explicit form proved (`adm_iff_explicit`, `cost_eq_explicit`); `Fin.append` splitting (`adm_append_iff`, `cost_append`) |
| Lemma 1.1(2) | `b ≥ 1 → Λ(a,b) → Λ(a+1,b−1)` (:77) | the same (:73) | equivalent by reindexing (`rung_shift`) |
| D1.2, Theorem 1.1 | `ρ` form (:69–71, :83) | `ρ` form (:68, :86) | equivalent to the `β` form of the Lean statements; see F-1 |
| Theorem 1.4 | as the spec (:86) | adds "N_T is also the least horizon at which some terminal law satisfies (4)–(6)" (:89) | a one-step consequence of `Digraph.wtc_iff_terminalLaw` and the definition of `N_T` |
| Theorem 1.5(iii) | as the spec (:90) | omits "X_N = {c,z} for N ≥ 2" from the statement; it is in the proof (:140) | weaker statement; Lean proves the spec's (`E1.feasibleSets`) |
| D2, Theorem 2.3 | `ε_k > 0` through convention C5 | **`ε_k > 0` missing** (:172, :178) | **F-2** |
| D3, CL | "`∃γ ∈ Γ_S(y)`, `γ ≤ V_f(y)`" (:118) | the same (:244) | equivalent to the spec's `∃ v` form (`Problem.CL`) |
| 3.6 | the paper's form `U = [0,1/4]`, `Z = X × U` (:127) | the same (:252); adds "P[[0,1]] and P[{0}] coincide for N ≥ 1" (:253) | the same admissible plans as the spec's form (F-1); the extra claim follows from `Example1.reach_eq` and `reachedTerminal_eq` |
| D4, policies | sets `Π_N(x)` of pairs `(u, σ)` (:138) | the same (:317) | equivalent to the inductive `Policy` of the spec's code block |
| 4.4 | as the spec (:150–153) | "Assume RS_N" scopes over all three bullets (:333–336) | weaker than the spec in the second bullet (**F-2**) |
| D5.1 | successor sets as a finite list per state (:161) | the same (:391) | equivalent to `Finset (Finset X)` for `CPre` and `RSF` |
| 5.4 | complexity classification (:181) | the same, with a paper proof (:404, :439–474) | not a Lean target (spec:338, :349) |
| 5.4b / D5.3 | DNF families with terms of at least one literal (:183) | Lemma 5.2 (:456–462) | equivalent to `DualRail.Presentation`. A constant-true `G_j` gets the terms `b_1` and `¬b_1`, a constant-false one gets no term. |
| 5.5(a), (c) | "If ∃N RSF_N, then N^r_S ≤ 2^m"; (c) "with N^r_S < ∞" (:186, :188) | the same (:406, :408) | agree with spec revision 7 (spec:351, :353) and with `Nominal.onset_le_two_pow`; amendment A-3 |
| D6.1–D6.4 | signal families `𝒰_t`; ROT on ℝ² with the ODE, "equivalently" the explicit rotation (:195–212) | the same (:518–543) | equivalent to the spec's one signal type with `dur` and the explicit flow on ℂ; both documents say so |
| 6.1 | the first form only (:216) | the same (:536) | Lean states both forms (`CT.sh_iff`) |
| 6.5 | the formal statement (:223) | adds informal sentences (:551) | **F-2** |
| Test data | :229–243 | §8 | agree with the controls of spec §10. The reviewer recomputed `q_1`–`q_5` and `q_∞` to 14 digits: `0.25`, `0.95710678118…`, `1.23909976416…`, `1.30505856773…`, `1.31882720773…`, `1.32235015103…`. The printed values are their truncations. `W_n` onsets `(n−1)² + 1` for `n = 2…14` and `D_ε` for `ε = 1/100` check by hand. |

### 5.2 What the companion documents say about the Lean development

| Claim | Where | Verdict |
|---|---|---|
| everything is proved in Lean except the 5.4 complexity classification (proved on paper) and the cited 5.5(c) | Statements.md:6; with_Proofs.md:9 | accurate for the Lean targets (§6, §7). Two formulation differences are not named (F-1). |
| the rotation example works on ℂ, identified with ℝ², with the explicit flow; the ODE is not formalized | Statements.md:6; with_Proofs.md:9 | accurate (`Rot.flow`, `Rot.e`; THEOREM_MAP note 49) |
| the remarks under "Reading" and in the comparisons are not part of the theorems | with_Proofs.md:9 | accurate, but the informal sentences inside Theorem 6(5) are not under "Reading" (F-2) |
| Lemmas 1.2, 5.1 and 5.2 are proof steps; the Lean proofs use their own constructions; Lemma 5.2's statement is formalized as 5.4b | with_Proofs.md:9 | accurate: Lean realises up-sets with the path gadget, disjoint unions and the 2-cycle (`exists_digraph_rung_iff`). Lemma 5.1 (the Turing-machine network) is part of the complexity proof and not formalized. Lemma 5.2 is an instance of `DualRail.cpre_enc` / `orbit` with `exists_presentation`. |
| the Lean statements were written from the spec, which contains no proofs, so the Lean proofs were developed without this document | with_Proofs.md:9 | consistent with the record the reviewer can see: neither companion document is in the repository snapshot reviewed for M9, nor in `1.zip`; the spec contains no proofs (spec:19). The authoring process itself is beyond what the reviewer can verify. |
| `docs/THEOREM_MAP.md` maps every item; README explains building and checking; VALIDATION records the clean build and the audit with its counts; every milestone has an independent review | Statements.md:6; with_Proofs.md:674 | accurate |
| the control examples were re-implemented from the spec's text and pass (outside Lean) | with_Proofs.md:666 | concerns scripts outside the repository; not checked |

## 6. Item 4: audit, checks and regression

- **Build.** `lake build` in the repository: `Build completed successfully (5572 jobs)`. The scratch copy was synced to the current state (a `diff -rq` against the repository showed no difference apart from `.lake`) and rebuilt: only `LeanMPCTheorems.Controls` and the root module recompiled, as only a docstring changed. The full clean build from an empty `.lake` was done in REVIEW_M9 §5, with Lean sources identical apart from `Controls.lean:16`.
- **Audit.** `lake env lean scripts/Audit.lean` exits 0. It prints:
  - `axiom audit passed: 116 endpoints and 326 supporting declarations use only propext, Classical.choice, Quot.sound`;
  - `map check passed: 1374 code spans and 2390 identifier words in THEOREM_MAP name 436 library declarations (720 in the library), all of them audited; every other word is in the allowlist (270 entries); no declaration is listed twice`.
- **Axiom lines.** The 442 `ok` lines are identical to the M9 run: 416 use all three axioms, 7 `[propext, Quot.sound]`, 2 `[propext]`, 17 none. The 444 output lines equal VALIDATION.md:182–625 byte for byte.
- **Item check.** `python scripts/check_items.py`: `item check passed: all 112 rows of the endpoint tables and all 22 rows of the coverage tables of THEOREM_MAP are present, and no other row`.
- **Independent citation check.** My resolver over THEOREM_MAP finds 430 cited library declarations. The only unaudited ones are `Rot.Cost.zero` and `Rot.Cost.sq`, constructors of the audited `Rot.Cost`.
- **Forbidden constructs.** The two searches of VALIDATION (`sorry|admit|native_decide|implemented_by|unsafe`, and `axiom` declarations) find nothing.
- **File/line entries.** All 419 table entries of THEOREM_MAP are correct. The script flags 14 names, all notation in text columns: the 13 of REVIEW_M9 §9, plus `y` in the new "stronger" note at :77.
- **Tables.** No table of THEOREM_MAP, VALIDATION, README, CLAUDE.md, the spec or the two companion documents has a broken row.
- **Regression.** All 11 earlier scratch files were run again, and every output is byte-identical to its first run:
  - `ReviewAxioms` (M1–M2), `ReviewM3` to `ReviewM8`;
  - `ReviewM8b` (the one-step derivations of note 46);
  - `ReviewM9` (the elaborated types of all 442 audited declarations and every definition);
  - `ReviewM9b` (recursion equations, binder types, equivalence lemmas);
  - `ReviewM9d` (the axioms of all 1 307 library constants).
- **Declaration list.** The list of library declarations is byte-identical to the one taken at M8.

**So no statement, definition, proof dependency or axiom set has changed since the reviews.**

## 7. The acceptance criteria of spec §12

| § | Criterion | Evidence | Status |
|---|---|---|---|
| 12.1 | build from a clean checkout with the pinned toolchain and Mathlib | REVIEW_M9 §5 (fresh copy without `.lake`, README's commands, exit 0); this round: repository build and incremental rebuild of the synced copy, both 5572 jobs; VALIDATION.md:30–98 | **met** |
| 12.2 | no gaps | the forbidden-construct searches find nothing; no `sorryAx` among the axioms of the 1 307 library constants | **met** |
| 12.3 | the audit covers every §11 declaration and fails on other axioms | 116 endpoints and 326 supporting declarations; only the three permitted axioms; test G fails as it should | **met** |
| 12.4 | statements exact, or stronger by one named step; equivalence lemmas; THEOREM_MAP records declaration, file and line | REVIEW_M9 §3; all five stronger declarations are now labelled with their step (M9-1), and each step type-checks; 419 file/line entries correct | **met** |
| 12.5 | every control proved | 13 of 13, exact (REVIEW_M9 §3.4; unchanged) | **met** |
| 12.6 | VALIDATION records Lean version, Mathlib revision, date, commands, audit output and counts | VALIDATION.md:6–26, :61–98 (re-runs for revision 7), :158–177 (counts), :182–625 (output, identical to the live run), :628–644 (negative tests) | **met** |
| 12.7 | every milestone reviewed; every finding resolved or accepted | REVIEW_M1_M2 … REVIEW_M9 and this file; THEOREM_MAP.md:588–677 records the resolution of every finding of M1–M9 | **met for M1–M9.** F-1 to F-3 and N-1 to N-3 of this file still need a recorded resolution or acceptance. |

## 8. Requested actions

The task instructions said not to edit existing files, so the actions below are left to the owners named. None of them touches Lean.

| Owner | Action | Finding |
|---|---|---|
| Prover | In both companion documents' Lean notes, name Example 1's formulation and the `ρ` form of Theorem 1.1. | F-1 |
| Prover | with_Proofs.md: add `ε_k > 0` at :172; attach "Assume RS_N" to the first bullet of Theorem 4(4); move the informal sentences of Theorem 6(5) under "Reading". | F-2 |
| Prover | README.md:147–149: mention amendment A-3. README.md:109: add `docs/REVIEW_M9_FINAL.md`. | F-3 |
| Prover (or Leader: accept) | `check_items.py`: use `r"\|"` and set UTF-8 output. | N-1 |
| Prover (or Leader: accept) | THEOREM_MAP.md:31: header "(revision amended)". :539: "every claim", or list the descriptive phrases of N-2. | N-2 |
| Owner of the repository | Remove `1.zip` or add it to `.gitignore`, unless it is intended. | N-3 |
| Prover | Link this file from THEOREM_MAP's reviewer record, with the resolution or acceptance of each finding above. | §12.7 |

## 9. Final verdict

**Does the project meet every criterion of spec §12?**
- **Yes, for criteria 12.1 to 12.6.** Every Lean target of spec revision 7 is proved: 116 endpoints, all 13 controls, and every definition as specified. 111 endpoints are exact, and 5 are stronger by a named, type-checked one-step derivation. The library builds from a clean checkout with the pinned versions and contains no gaps. All of its 1 307 constants use only `propext`, `Classical.choice` and `Quot.sound`. VALIDATION records all of this.
- **Criterion 12.7 is met for all findings of M1–M9**, each of which is resolved or accepted in THEOREM_MAP. It becomes complete when the six documentation findings of this file are resolved or accepted there. None of them concerns a Lean statement, a definition, a proof, the audit or a control.

So nothing in the Lean development stands between the project and acceptance.
