# Validation record

Spec §12.6: toolchain, Mathlib revision, date, commands, audit output, number of declarations
audited. Specification: spec 2026-12-10, revision 7. This is the final record (milestone M9, with the update for revision 7).

## Environment

| Item | Value |
|---|---|
| Date | 2026-12-10 (final check, M9) |
| Milestones validated | M1–M9 after the review fixes of `docs/REVIEW_M1_M2.md` and `docs/REVIEW_M3.md` to `docs/REVIEW_M9.md` (the final review); all 13 controls C1.1–C6.1 |
| Lean | `leanprover/lean4:v4.36.0` (`Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`) |
| Mathlib | tag `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (2026-11-16); its `lean-toolchain` is `leanprover/lean4:v4.36.0` |
| Other dependencies | pinned in `lake-manifest.json` (batteries `b4b25a38`, aesop `66ff77cf`, Qq `ff055a2f`, proofwidgets `2f0f3520`, importGraph `8370c640`, LeanSearchClient `4fb58e74`, plausible `054b228c`, Cli `50810f72`) |
| Options | `autoImplicit = false`, `relaxedAutoImplicit = false` (`lakefile.toml`) |

## Commands

Run from the project root:

```
lake exe cache get                 # fetches Mathlib and downloads its build (never compiled locally)
lake build                         # builds the library
lake env lean scripts/Audit.lean   # axiom audit and THEOREM_MAP coverage check
python scripts/check_items.py      # every row that maps an item of the spec is in THEOREM_MAP (Python 3)
```

## Results

### Clean checkout (spec §12.1)

The repository was copied to a new folder `D:/mpc_clean_m9` without any build outputs: the files
`.gitignore`, `CLAUDE.md`, `LeanMPCTheorems.lean`, `MPC_Six_Theorems_Lean_Spec.md`, `README.md`,
`lake-manifest.json`, `lakefile.toml`, `lean-toolchain` and the folders `LeanMPCTheorems/`,
`docs/` and `scripts/`; no `.lake` folder. In that folder (times in UTC):

| Step | Command | Result |
|---|---|---|
| 1 (2026-12-09 23:14) | `lake exe cache get` | fetched Mathlib at commit `fc4f59e5…` and the other dependencies of `lake-manifest.json` from GitHub, built the `cache` tool, and unpacked 9116 Mathlib build files (`Completed successfully in 228003 ms`); exit code 0 |
| 2 (23:22) | `lake build` | `Build completed successfully (5572 jobs)`: the 21 library targets (`LeanMPCTheorems` and its 20 modules) were compiled, with no error and no warning; exit code 0 |
| 3 (23:26) | `lake env lean scripts/Audit.lean` | both checks passed; exit code 0 |

The copy was taken before the last edits of M9, which changed only `docs/`, `scripts/`,
`README.md` and `CLAUDE.md`. A byte comparison (`cmp`) found every file under `LeanMPCTheorems/`,
`LeanMPCTheorems.lean`, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` identical to the
final working copy. The final `docs/`, `scripts/`, `README.md` and `CLAUDE.md` were then copied
in, and in the clean folder:

```
### 2026-12-09 23:27:14 UTC lake build (up to date)
Build completed successfully (5572 jobs).
### lake env lean scripts/Audit.lean
axiom audit passed: 116 endpoints and 326 supporting declarations use only propext, Classical.choice, Quot.sound
map check passed: 747 backticked identifiers in THEOREM_MAP name 435 library declarations (720 in the library), all of them audited; no declaration is listed twice
exit 0
### python scripts/check_items.py
item check passed: all 81 item labels of the spec have a row in the endpoint tables of THEOREM_MAP
exit 0
```

After the fixes of `docs/REVIEW_M9.md` (which changed only `docs/`, `scripts/`, `README.md` and
`CLAUDE.md`), the Lean sources were compared again with the clean folder (identical), the final
`docs/`, `scripts/` (including `scripts/map_allowlist.txt`), `README.md` and `CLAUDE.md` were
copied in, and in the clean folder:

```
### 2026-12-10 08:14:14 UTC lake build (up to date)
Build completed successfully (5572 jobs).
### lake env lean scripts/Audit.lean
axiom audit passed: 116 endpoints and 326 supporting declarations use only propext, Classical.choice, Quot.sound
map check passed: 1358 code spans and 2367 identifier words in THEOREM_MAP name 436 library declarations (720 in the library), all of them audited; every other word is in the allowlist (268 entries); no declaration is listed twice
exit 0
### python scripts/check_items.py
item check passed: all 112 rows of the endpoint tables and all 22 rows of the coverage tables of THEOREM_MAP are present, and no other row
exit 0
```

**Update for spec revision 7** (2026-12-10). Revision 7 adds the hypothesis `N^r_S < ∞` to the
cited bound 5.5(c), which is not a Lean target (THEOREM_MAP, spec amendment A-3). The project
changed only in its citations of the revision (THEOREM_MAP, VALIDATION, README, CLAUDE.md, and
the docstring of `LeanMPCTheorems/Controls.lean`), the A-3 record, README's statement of the onset
bounds, the 5.5(c) row of `scripts/check_items.py`, and two file names added to
`scripts/map_allowlist.txt`. The changed files (including `Controls.lean`, after which a byte
comparison found all Lean sources identical again) were copied into the clean folder, and there:

```
### 2026-12-10 08:40:57 UTC lake build
✔ Built LeanMPCTheorems.Controls
Build completed successfully (5572 jobs).
### 2026-12-10 08:42:26 UTC lake env lean scripts/Audit.lean
axiom audit passed: 116 endpoints and 326 supporting declarations use only propext, Classical.choice, Quot.sound
map check passed: 1374 code spans and 2390 identifier words in THEOREM_MAP name 436 library declarations (720 in the library), all of them audited; every other word is in the allowlist (270 entries); no declaration is listed twice
exit 0
### python scripts/check_items.py
item check passed: all 112 rows of the endpoint tables and all 22 rows of the coverage tables of THEOREM_MAP are present, and no other row
exit 0
```

### Build in the working copy

Clean rebuild of the working copy (`.lake/build` removed first):

```
✔ Built LeanMPCTheorems.Basic.Problem
✔ Built LeanMPCTheorems.Basic.Lemma0
✔ Built LeanMPCTheorems.Basic.Properties
✔ Built LeanMPCTheorems.Ladder.Rungs
✔ Built LeanMPCTheorems.Robust.Policies
✔ Built LeanMPCTheorems.Ladder.Profiles
✔ Built LeanMPCTheorems.Terminal.Reached
✔ Built LeanMPCTheorems.Sampled.System
✔ Built LeanMPCTheorems.Committed
✔ Built LeanMPCTheorems.Ladder.Onsets
✔ Built LeanMPCTheorems.Robust.MinMax
✔ Built LeanMPCTheorems.Sampled.Shift
✔ Built LeanMPCTheorems.Robust.Finite
✔ Built LeanMPCTheorems.Ladder.Realisation
✔ Built LeanMPCTheorems.Terminal.Example1
✔ Built LeanMPCTheorems.Sampled.Rotation
✔ Built LeanMPCTheorems.Robust.Counter
✔ Built LeanMPCTheorems.Robust.DualRail
✔ Built LeanMPCTheorems.Robust.Nominal
✔ Built LeanMPCTheorems.Controls
✔ Built LeanMPCTheorems
Build completed successfully (5572 jobs).
```

No errors and no warnings (in particular no `declaration uses 'sorry'`).

### Forbidden constructs (spec §12.2)

```
grep -rnwE "sorry|admit|native_decide|implemented_by|unsafe" LeanMPCTheorems LeanMPCTheorems.lean scripts
grep -rnE "^\s*(private |protected |noncomputable )*axiom\b" LeanMPCTheorems LeanMPCTheorems.lean scripts
```

Both searches return nothing.

### Axiom audit (spec §12.3) and coverage check

`scripts/Audit.lean` imports the whole library and runs two checks.

1. **Axioms.** It runs `Lean.collectAxioms` on every listed declaration and fails
   (`throwError`) if any axiom other than `propext`, `Classical.choice` and `Quot.sound` occurs.
2. **Coverage of THEOREM_MAP** (revised after `docs/REVIEW_M9.md`, M9-4). It parses
   `docs/THEOREM_MAP.md` as Markdown code spans over the whole file (a run of `k` backticks is
   closed by the next run of exactly `k`; spans may cross line breaks; an unclosed run fails). It
   reads every identifier-like word inside each span (dropping a leading `MPC.` or `.`) and
   resolves it against the declarations of the library's modules (constructors, recursors,
   projections, instances and internal declarations excluded): a word names every declaration
   whose full name ends with its components. It fails if a named declaration is not in
   `auditEndpoints ++ auditSupport`; if a word names no library declaration and is not in the
   allowlist `scripts/map_allowlist.txt` (270 entries: Lean and Mathlib names, keywords,
   namespaces, constructors and fields of audited declarations, dot-notation expressions, file
   names, and the notation of the spec); if an `MPC.`-qualified word does not resolve; or if a
   declaration is listed twice.

**Final counts: 442 declarations audited.**

- **116 endpoints:** the 100 declarations of spec §11 (revision 7; unchanged since revision 6),
  the 13 controls C1.1–C6.1, and the 3 declarations for the remarks of 2.3 and 3.2.
- **326 supporting declarations:** all definitions of D0–D6 and every other declaration that
  `docs/THEOREM_MAP.md` cites by name (equivalence lemmas, defining equations, auxiliary and
  sanity lemmas, the counterexamples behind spec amendments A-1 and A-2, and the systems of the
  examples and controls). The coverage check confirms that the 436 library declarations named in
  THEOREM_MAP are all among the 442.

416 declarations use exactly `propext`, `Classical.choice`, `Quot.sound`. Seven use only
`propext` and `Quot.sound`: the edge `Finset`s of E1, C1.2, C1.3 and C1.4,
`Counter.testBit_succ_eq`, `DualRail.Term` and `warmPlan`. Two use only `propext`:
`neZero_iff_one_le` and `Digraph.Gadget.T`. Seventeen use no axiom:
- six D1 definitions;
- the state types of C4.1, C4.2 and E1;
- `exists_forall_eq_iff_nonempty_unique`;
- the definitions `Digraph.unionE`, `Digraph.unionT`, `Digraph.Gadget.Vtx`, `Digraph.Gadget.E`,
  `Digraph.Cycle.E` and `Digraph.Cycle.T`;
- the type `Rot.Cost`.

Output of `lake env lean scripts/Audit.lean` (final state):

```
ok  MPC.Problem.adm_iff_explicit: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.cost_eq_explicit: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.adm_append_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.cost_append: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.value_succ: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.reach_succ_subset: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.mem_reach_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.rung_succ_right: [propext, Classical.choice, Quot.sound]
ok  MPC.rung_shift: [propext, Classical.choice, Quot.sound]
ok  MPC.trueRungs_isUpSet: [propext, Classical.choice, Quot.sound]
ok  MPC.rung_iff_shiftProp: [propext, Classical.choice, Quot.sound]
ok  MPC.rung_zero_iff_wtc: [propext, Classical.choice, Quot.sound]
ok  MPC.rung_diag_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.wtc_of_terminalLaw: [propext, Classical.choice, Quot.sound]
ok  MPC.terminalLaw_of_wtc_of_attained: [propext, Classical.choice, Quot.sound]
ok  MPC.terminalLaw_of_wtc_of_finite: [propext, Classical.choice, Quot.sound]
ok  MPC.profile_admissible: [propext, Classical.choice, Quot.sound]
ok  MPC.trueRungs_eq_ofProfile: [propext, Classical.choice, Quot.sound]
ok  MPC.ofProfile_profileOf: [propext, Classical.choice, Quot.sound]
ok  MPC.profileOf_ofProfile: [propext, Classical.choice, Quot.sound]
ok  MPC.onsetS_le_onsetT: [propext, Classical.choice, Quot.sound]
ok  MPC.onsetS_eq_one_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.shiftProp_iff_onsetS_le: [propext, Classical.choice, Quot.sound]
ok  MPC.wtc_iff_onsetT_le: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.wtc_iff_terminalLaw: [propext, Classical.choice, Quot.sound]
ok  MPC.realisation: [propext, Classical.choice, Quot.sound]
ok  MPC.rung_implication_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.onset_pair_realised: [propext, Classical.choice, Quot.sound]
ok  MPC.E1.trueRungs: [propext, Classical.choice, Quot.sound]
ok  MPC.E1.onsets: [propext, Classical.choice, Quot.sound]
ok  MPC.E1.no_terminalLaw: [propext, Classical.choice, Quot.sound]
ok  MPC.E1.feasibleSets: [propext, Classical.choice, Quot.sound]
ok  MPC.onsetS_of_unique: [propext, Classical.choice, Quot.sound]
ok  MPC.committed_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.warm_descent: [propext, Classical.choice, Quot.sound]
ok  MPC.warm_summable: [propext, Classical.choice, Quot.sound]
ok  MPC.warm_exists: [propext, Classical.choice, Quot.sound]
ok  MPC.value_bot_lt_of_nonneg: [propext, Classical.choice, Quot.sound]
ok  MPC.value_bot_lt_of_finite: [propext, Classical.choice, Quot.sound]
ok  MPC.committed_converse: [propext, Classical.choice, Quot.sound]
ok  MPC.warmClass_antitone: [propext, Classical.choice, Quot.sound]
ok  MPC.warmValue_mono: [propext, Classical.choice, Quot.sound]
ok  MPC.rung_committed_mono: [propext, Classical.choice, Quot.sound]
ok  MPC.rep_one_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.rep_full_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.reachedTerminal_eq: [propext, Classical.choice, Quot.sound]
ok  MPC.cl_imp_wtc: [propext, Classical.choice, Quot.sound]
ok  MPC.wtc_iff_inter_reach: [propext, Classical.choice, Quot.sound]
ok  MPC.wtc_iff_cl_inter_reach: [propext, Classical.choice, Quot.sound]
ok  MPC.gamma_attained_of_finite: [propext, Classical.choice, Quot.sound]
ok  MPC.wtcFamily_sUnion: [propext, Classical.choice, Quot.sound]
ok  MPC.clFamily_sUnion: [propext, Classical.choice, Quot.sound]
ok  MPC.largest_terminal_mono: [propext, Classical.choice, Quot.sound]
ok  MPC.noGain_of_attained: [propext, Classical.choice, Quot.sound]
ok  MPC.gapExample: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.reach_eq: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.feasible_eq: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.q_strictMono: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.q_tendsto: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.iUnion_feasible: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.classical: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.zero_unique_optimal: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.closedLoop: [propext, Classical.choice, Quot.sound]
ok  MPC.cl_iff_exists_terminalLaw: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.Policy.bot_lt_J: [propext, Classical.choice, Quot.sound]
ok  MPC.Robust.value_succ: [propext, Classical.choice, Quot.sound]
ok  MPC.Robust.rs_iff_sigma: [propext, Classical.choice, Quot.sound]
ok  MPC.Robust.pointwise_imp_sigma: [propext, Classical.choice, Quot.sound]
ok  MPC.Robust.sigma_iff_pointwise_of_det: [propext, Classical.choice, Quot.sound]
ok  MPC.Robust.rs_iff_shiftProp_of_det: [propext, Classical.choice, Quot.sound]
ok  MPC.Robust.sigma_chain: [propext, Classical.choice, Quot.sound]
ok  MPC.Robust.rs_succ: [propext, Classical.choice, Quot.sound]
ok  MPC.Robust.closedLoop_exists: [propext, Classical.choice, Quot.sound]
ok  MPC.Robust.closedLoop_bound: [propext, Classical.choice, Quot.sound]
ok  MPC.Robust.closedLoop_converse: [propext, Classical.choice, Quot.sound]
ok  MPC.Robust.sigma_iff_rsf: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.rsf_succ: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.rsf_iff_eventuallyConst: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.onset_le_two_pow: [propext, Classical.choice, Quot.sound]
ok  MPC.Counter.orbit: [propext, Classical.choice, Quot.sound]
ok  MPC.Counter.onset: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.cpre_iff_monotone: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.decision_criterion: [propext, Classical.choice, Quot.sound]
ok  MPC.DualRail.exists_presentation: [propext, Classical.choice, Quot.sound]
ok  MPC.DualRail.cpre_enc: [propext, Classical.choice, Quot.sound]
ok  MPC.DualRail.orbit: [propext, Classical.choice, Quot.sound]
ok  MPC.DualRail.rsf_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Nominal.Y_succ: [propext, Classical.choice, Quot.sound]
ok  MPC.Nominal.preR_sUnion: [propext, Classical.choice, Quot.sound]
ok  MPC.Nominal.rsf_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Nominal.onset_le_two_pow: [propext, Classical.choice, Quot.sound]
ok  MPC.Wielandt.onset: [propext, Classical.choice, Quot.sound]
ok  MPC.CT.value_add: [propext, Classical.choice, Quot.sound]
ok  MPC.CT.reach_add_subset: [propext, Classical.choice, Quot.sound]
ok  MPC.CT.diag_shift: [propext, Classical.choice, Quot.sound]
ok  MPC.CT.diag_mono: [propext, Classical.choice, Quot.sound]
ok  MPC.CT.sh_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.CT.sh_mono: [propext, Classical.choice, Quot.sound]
ok  MPC.CT.sh_mul: [propext, Classical.choice, Quot.sound]
ok  MPC.CT.sh_of_terminal: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.sh_nat: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.not_sh: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.sh_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C1_1: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C1_2: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C1_3: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C1_4: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C2_1: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C3_1: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C3_2: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C4_1: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C4_2: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C5_1: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C5_2: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C5_3: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C6_1: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.finalState: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.Adm: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.cost: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.admSet: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.value: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.feasible: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.reach: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.R: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.prefixState: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.prefixState_zero: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.prefixState_succ_of_lt: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.mem_feasible_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.feasibilityOnly_eq_self: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.Pre: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.prefixCost: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.cost_append_eq: [propext, Classical.choice, Quot.sound]
ok  MPC.ereal_coe_add_iInf: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.finalState_eq_prefixState: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.adm_iff_pre: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.cost_eq_prefixCost: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.TerminalLawAt: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.TerminalLaw: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.ShiftProp: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.WTC: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.IsFeasibilityOnly: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.feasibilityOnly: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.StrongFeasible: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.problem: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.shiftedPlan: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.IsClosedLoop: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.strongFeasible_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.adm_iff_walk: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.shiftedPlan_mem_admSet_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.cost_shiftedPlan: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.shiftedPlan_of_terminalLawAt: [propext, Classical.choice, Quot.sound]
ok  MPC.neZero_iff_one_le: [propext]
ok  MPC.Problem.Rung: [propext, Classical.choice, Quot.sound]
ok  MPC.Omega: []
ok  MPC.Problem.trueRungs: [propext, Classical.choice, Quot.sound]
ok  MPC.IsUpSet: []
ok  MPC.principalUpSet: []
ok  MPC.Problem.profile: [propext, Classical.choice, Quot.sound]
ok  MPC.IsAdmissibleProfile: []
ok  MPC.ofProfile: []
ok  MPC.profileOf: [propext, Classical.choice, Quot.sound]
ok  MPC.rhoOf: []
ok  MPC.Problem.onsetS: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.onsetT: [propext, Classical.choice, Quot.sound]
ok  MPC.rhoOf_eq_neg_one_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.rhoOf_add_one: [propext, Classical.choice, Quot.sound]
ok  MPC.rhoOf_injective: [propext, Classical.choice, Quot.sound]
ok  MPC.InfAttained: [propext, Classical.choice, Quot.sound]
ok  MPC.infAttained_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.infAttained_of_finite: [propext, Classical.choice, Quot.sound]
ok  MPC.attained_of_wtc_of_finite: [propext, Classical.choice, Quot.sound]
ok  MPC.terminalLaw_of_wtc_of_attained_needs_maps: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.Rep: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.warmClass: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.warmValue: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.IsWarmSeq: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.mem_warmClass_iff_of_le: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.rep_iff_of_le: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.rep_iff_warmValue_le: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.warmClass_append: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.warmValue_append: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.withTerminal: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.Gamma: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.WTCSet: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.CL: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.wtcFamily: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.clFamily: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.wStar: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.cStar: [propext, Classical.choice, Quot.sound]
ok  MPC.GapExample.problem: [propext, Classical.choice, Quot.sound]
ok  MPC.cl_iff_exists_terminalLaw_needs_maps: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.Policy: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.Policy.J: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.Policy.firstInput: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.value: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.feasible: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.Succ: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.Rr: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.RS: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.SigmaCond: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.Pointwise: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.RSF: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.IsDisturbanceRule: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.detProblem: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.Policy.J_leaf: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.Policy.J_node: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.Policy.firstInput_node: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.rs_succ_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.Policy.exists_eq_node: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.Policy.firstInput_mem: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.Policy.J_nonneg: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.Policy.J_eq_zero: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.exists_family_lt: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.value_zero_of_mem: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.value_zero_of_notMem: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.value_eq_top_of_notMem: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.value_det: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.Rr_det: [propext, Classical.choice, Quot.sound]
ok  MPC.RobustProblem.iSup_of_det: [propext, Classical.choice, Quot.sound]
ok  MPC.ereal_le_of_forall_real_gt: [propext, Classical.choice, Quot.sound]
ok  MPC.ereal_le_coe_add_of_forall_gt: [propext, Classical.choice, Quot.sound]
ok  MPC.ereal_coe_sub_add: [propext, Classical.choice, Quot.sound]
ok  MPC.ereal_sub_add_le_sub_add: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.ER: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.ER2: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.ERState: []
ok  MPC.Controls.ER2State: []
ok  MPC.Controls.value_succ_unit_bool: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.ER_value_zero: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.ER_value_one: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.ER_value_two: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.ER_sigma_one: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.profile_le_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.profile_eq_top_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.profileOf_le_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.profileOf_eq_top_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.IsAdmissibleProfile.le_sub: [propext, Classical.choice, Quot.sound]
ok  MPC.profile_eq_profileOf_trueRungs: [propext, Classical.choice, Quot.sound]
ok  MPC.profileOf_principalUpSet: [propext, Classical.choice, Quot.sound]
ok  MPC.onsetS_le: [propext, Classical.choice, Quot.sound]
ok  MPC.le_onsetS: [propext, Classical.choice, Quot.sound]
ok  MPC.onsetT_le: [propext, Classical.choice, Quot.sound]
ok  MPC.le_onsetT: [propext, Classical.choice, Quot.sound]
ok  MPC.shiftProp_mono: [propext, Classical.choice, Quot.sound]
ok  MPC.wtc_mono: [propext, Classical.choice, Quot.sound]
ok  MPC.shiftProp_of_wtc: [propext, Classical.choice, Quot.sound]
ok  MPC.onsetS_eq_of: [propext, Classical.choice, Quot.sound]
ok  MPC.onsetS_eq_top_of: [propext, Classical.choice, Quot.sound]
ok  MPC.onsetT_eq_of: [propext, Classical.choice, Quot.sound]
ok  MPC.onsetT_eq_top_of: [propext, Classical.choice, Quot.sound]
ok  MPC.onsets_of_trueRungs_eq_principal: [propext, Classical.choice, Quot.sound]
ok  MPC.trueRungs_eq_principal_of: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.mem_feasible_succ_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.value_eq_zero_of_isFeasibilityOnly: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.rung_iff_of_isFeasibilityOnly: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.rung_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.stepF: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.stepR: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.iterF: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.iterR: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.feasible_eq_iterF: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.reach_eq_iterR: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.rung_iff_finset: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.rung_iff_le_add: [propext, Classical.choice, Quot.sound]
ok  MPC.exists_forall_eq_iff_nonempty_unique: []
ok  MPC.E1.State: []
ok  MPC.E1.edges: [propext, Quot.sound]
ok  MPC.E1.E: [propext, Classical.choice, Quot.sound]
ok  MPC.E1.problem: [propext, Classical.choice, Quot.sound]
ok  MPC.E1.rung_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C12.problem: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C12.E: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C12.edges: [propext, Quot.sound]
ok  MPC.Controls.C12.rung_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C13.problem: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C13.E: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C13.edges: [propext, Quot.sound]
ok  MPC.Controls.C13.not_rung: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C14.problem: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C14.E: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C14.edges: [propext, Quot.sound]
ok  MPC.Controls.C14.rung_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.profile_onsets_of_principal: [propext, Classical.choice, Quot.sound]
ok  MPC.trueRungs_eq_ofProfile_of: [propext, Classical.choice, Quot.sound]
ok  MPC.exists_digraph_rung_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.mem_feasible_of_loop: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.mem_reach_of_loop: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.mem_feasible_succ_of_loop: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.Cycle.mem_reach: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.unionE: []
ok  MPC.Digraph.unionT: []
ok  MPC.Digraph.union_mem_feasible: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.union_mem_reach: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.union_rung_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.Gadget.Vtx: []
ok  MPC.Digraph.Gadget.E: []
ok  MPC.Digraph.Gadget.T: [propext]
ok  MPC.Digraph.Gadget.v_mem_feasible: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.Gadget.v_mem_reach: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.Gadget.rung_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.Cycle.E: []
ok  MPC.Digraph.Cycle.T: []
ok  MPC.Digraph.Cycle.mem_feasible: [propext, Classical.choice, Quot.sound]
ok  MPC.Digraph.Cycle.not_rung: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.problem: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.q: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.qInf: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.pPlan: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.q_one: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.q_succ: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.q_lt_succ: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.q_le_two: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.q_lt_qInf: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.qInf_pos: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.qInf_fixed: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.fixed_unique: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.mem_feasible_iff_sq: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.cost_eq_sum: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.adm_seq: [propext, Classical.choice, Quot.sound]
ok  MPC.Example1.shiftedPlan_pPlan: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.cpre: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.feas: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.RSF: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.onset: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.IsNominal: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.R: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.Y: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.preR: [propext, Classical.choice, Quot.sound]
ok  MPC.exists_iterate_eq_iterate_succ: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.feas_zero: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.feas_succ: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.cpre_mono: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.cpre_empty: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.mem_R: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.onset_le: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.le_onset: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.rsf_of_subset: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.feas_subset_succ_of_rsf: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.feas_stable: [propext, Classical.choice, Quot.sound]
ok  MPC.FinRobust.eventuallyConst_of_rsf: [propext, Classical.choice, Quot.sound]
ok  MPC.Counter.enc: [propext, Classical.choice, Quot.sound]
ok  MPC.Counter.succSets: [propext, Classical.choice, Quot.sound]
ok  MPC.Counter.system: [propext, Classical.choice, Quot.sound]
ok  MPC.Counter.testBit_succ_eq: [propext, Quot.sound]
ok  MPC.Counter.mem_enc: [propext, Classical.choice, Quot.sound]
ok  MPC.Counter.all_ones_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Counter.cpre_enc: [propext, Classical.choice, Quot.sound]
ok  MPC.DualRail.Term: [propext, Quot.sound]
ok  MPC.DualRail.Sat: [propext, Classical.choice, Quot.sound]
ok  MPC.DualRail.Presentation: [propext, Classical.choice, Quot.sound]
ok  MPC.DualRail.minterm: [propext, Classical.choice, Quot.sound]
ok  MPC.DualRail.rails: [propext, Classical.choice, Quot.sound]
ok  MPC.DualRail.enc: [propext, Classical.choice, Quot.sound]
ok  MPC.DualRail.system: [propext, Classical.choice, Quot.sound]
ok  MPC.DualRail.mem_enc: [propext, Classical.choice, Quot.sound]
ok  MPC.DualRail.rails_subset_enc: [propext, Classical.choice, Quot.sound]
ok  MPC.DualRail.enc_injective: [propext, Classical.choice, Quot.sound]
ok  MPC.DualRail.sat_minterm: [propext, Classical.choice, Quot.sound]
ok  MPC.Wielandt.system: [propext, Classical.choice, Quot.sound]
ok  MPC.Wielandt.mem_semigroup_of_ge: [propext, Classical.choice, Quot.sound]
ok  MPC.Wielandt.not_mem_semigroup: [propext, Classical.choice, Quot.sound]
ok  MPC.Wielandt.mem_feas: [propext, Classical.choice, Quot.sound]
ok  MPC.Wielandt.not_rsf: [propext, Classical.choice, Quot.sound]
ok  MPC.Controls.C53.system: [propext, Classical.choice, Quot.sound]
ok  MPC.CTSystem: [propext, Classical.choice, Quot.sound]
ok  MPC.CTSystem.admSet: [propext, Classical.choice, Quot.sound]
ok  MPC.CTSystem.J: [propext, Classical.choice, Quot.sound]
ok  MPC.CTSystem.value: [propext, Classical.choice, Quot.sound]
ok  MPC.CTSystem.reach: [propext, Classical.choice, Quot.sound]
ok  MPC.CTSystem.SH: [propext, Classical.choice, Quot.sound]
ok  MPC.CTSystem.Diag: [propext, Classical.choice, Quot.sound]
ok  MPC.CTSystem.value_le_J: [propext, Classical.choice, Quot.sound]
ok  MPC.CTSystem.J_app: [propext, Classical.choice, Quot.sound]
ok  MPC.CTSystem.app_mem_admSet: [propext, Classical.choice, Quot.sound]
ok  MPC.CTSystem.exists_split: [propext, Classical.choice, Quot.sound]
ok  MPC.CTSystem.value_le_value_of: [propext, Classical.choice, Quot.sound]
ok  MPC.CTSystem.value_eq_top: [propext, Classical.choice, Quot.sound]
ok  MPC.CT.reach_anti: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.Signal: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.app: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.e: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.flow: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.sector: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.Cost: []
ok  MPC.Rot.cost: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.system: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.Tc: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.D: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.app_u: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.integral_app: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.integral_sq_app: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.Signal.abs_integral_le: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.e_add: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.e_int: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.e_eq_e: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.polar: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.mem_sector_of: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.mem_sector_unit: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.exists_signal: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.exists_zero_signal: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.reach_univ: [propext, Classical.choice, Quot.sound]
ok  MPC.Rot.mem_D_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.finalState_append: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.pre_append_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.prefixCost_append: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.prefixState_snoc: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.finalState_snoc: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.pre_snoc_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.adm_snoc_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.prefixCost_snoc: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.cost_snoc: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.coe_add_value: [propext, Classical.choice, Quot.sound]
ok  MPC.ereal_le_of_forall_pos_le_add: [propext, Classical.choice, Quot.sound]
ok  MPC.ereal_coe_add_le_coe_add_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.exists_lt_of_biInf_lt: [propext, Classical.choice, Quot.sound]
ok  MPC.biInf_le_coe_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.reach_antitone: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.finalState_mem_reach: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.value_zero_of_mem: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.value_zero_of_notMem: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.cost_nonneg: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.pre_succ_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.prefixCost_succ: [propext, Classical.choice, Quot.sound]
ok  MPC.rung_mono_right: [propext, Classical.choice, Quot.sound]
ok  MPC.rung_shift_iter: [propext, Classical.choice, Quot.sound]
ok  MPC.rung_one_iff_shiftProp: [propext, Classical.choice, Quot.sound]
ok  MPC.rung_zero_iff_wtc': [propext, Classical.choice, Quot.sound]
ok  MPC.warmPlan: [propext, Quot.sound]
ok  MPC.Problem.warmValue_le_iff: [propext, Classical.choice, Quot.sound]
ok  MPC.exists_warm_step: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.warmSeqOf: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.mem_admSet_withTerminal: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.value_withTerminal_anti: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.admSet_withTerminal_inter: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.gamma_inter_reach: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.reach_withTerminal: [propext, Classical.choice, Quot.sound]
ok  MPC.DualRail.succSets: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.shiftedPlan_castSucc: [propext, Classical.choice, Quot.sound]
ok  MPC.Problem.shiftedPlan_last: [propext, Classical.choice, Quot.sound]
axiom audit passed: 116 endpoints and 326 supporting declarations use only propext, Classical.choice, Quot.sound
map check passed: 1374 code spans and 2390 identifier words in THEOREM_MAP name 436 library declarations (720 in the library), all of them audited; every other word is in the allowlist (270 entries); no declaration is listed twice
```

**Negative checks** (after the fixes of `docs/REVIEW_M9.md`). The tests on THEOREM_MAP add or
delete one line in `docs/THEOREM_MAP.md`, run the check, and restore the file from a backup; a
byte comparison (`cmp`) confirmed each restore. The letters are those of `docs/REVIEW_M9.md` §4.2–4.3.

| Test | Change | Result |
|---|---|---|
| A | THEOREM_MAP names an unaudited declaration: `` `MPC.Rot.nil` `` | `map check FAILED: 1 declarations named in THEOREM_MAP are not audited: MPC.Rot.nil`; exit 1 |
| B | THEOREM_MAP names a non-existent declaration: `` `MPC.Rot.sh_nat_typo` `` | `map check FAILED: 1 names in THEOREM_MAP are neither library declarations nor in scripts/map_allowlist.txt: MPC.Rot.sh_nat_typo`; exit 1 (passed before M9-4) |
| C | an unaudited name inside a longer span: `` `Rot.nil hε` `` | `map check FAILED: 1 declarations named in THEOREM_MAP are not audited: MPC.Rot.nil`; exit 1 (passed before M9-4) |
| D | `` `MPC.Rot.nil` `` after a span that crosses a line break | `map check FAILED: 1 declarations named in THEOREM_MAP are not audited: MPC.Rot.nil`; exit 1 (passed before M9-4) |
| K | a single unclosed backtick | `map check FAILED: unclosed backtick run at offset 57280`; exit 1 |
| E | `MPC.Rot.sh_nat` listed twice in a copy of `scripts/Audit.lean` | `map check FAILED: the audit lists contain duplicates (443 entries, 442 distinct)`; exit 1 |
| F | `MPC.DualRail.succSets` removed from a copy of `scripts/Audit.lean` | `map check FAILED: 1 declarations named in THEOREM_MAP are not audited: MPC.DualRail.succSets`; exit 1 |
| G | a test theorem proved by `sorry` added to the audit lists of a scratch copy | `axiom audit FAILED: bogus: forbidden axioms [sorryAx]`; exit 1 |
| H | the only row of 6.4(c) deleted | `item check FAILED: missing endpoint row: 6.4(c)`; exit 1 |
| I | the row "4.2, deterministic case: `RS_N ⇔ S_N(P_g)`" deleted (other 4.2 rows remain) | `item check FAILED: missing endpoint row: 4.2, deterministic case: …`; exit 1 (passed before M9-5) |
| J | the D0.8 row of the coverage table deleted | `item check FAILED: missing coverage row: D0.8 \| "i.e. (u_1,…,u_{N−1}, κ_f(φ_N(x,u)))"`; exit 1 (passed before M9-5) |

### Coverage of the specification (spec §12.4)

`docs/THEOREM_MAP.md`, section "Coverage of the specification (M9)", places every sentence of the
spec that states or describes mathematics in one of three groups:
- **theorem parts and controls:** every part of Lemma 0, Lemma 1.1, Theorems 1–6 (each item,
  sub-item and separate claim) and every control has a row of the endpoint tables (item,
  declaration, file, line);
- **claims stated inside definitions** (D0.2, D0.7 twice, D0.8, D1.2 twice, Lemma 1.1(5), D3,
  D4 twice, D5.3): each with its declaration, file and line, or, for the "i.e." of Lemma
  1.1(5), recorded as a standard fact with its argument;
- **parts that are not Lean targets:** (a) the five parts the spec marks as outside the Lean
  development, each with the spec's reason (remarks of 3.6, D5.1 and D6.4; complexity
  classification of 5.4; Theorem 5.5(c)); (b) six explanatory or informative sentences (D0.6
  naming, D2 interpretation, D6.1 design comment, D6.4 "identified with the plane ℝ²" and "(a
  closed sector)", and the reference values of §10).

`python scripts/check_items.py` holds the full list of these rows (112 endpoint rows and 22
coverage rows) and checks it exactly:

```
item check passed: all 112 rows of the endpoint tables and all 22 rows of the coverage tables of THEOREM_MAP are present, and no other row
```

The file/line entries of THEOREM_MAP were checked by script against the sources; all match.

### Controls (spec §10; milestones of spec §13, revision 7)

| Control | Milestone | Declaration | Status |
|---|---|---|---|
| C1.1 | M4 | `MPC.Controls.C1_1` | proved |
| C1.2 | M4 | `MPC.Controls.C1_2` | proved |
| C1.3 | M4 | `MPC.Controls.C1_3` | proved |
| C1.4 | M4 | `MPC.Controls.C1_4` | proved |
| C2.1 | M4 | `MPC.Controls.C2_1` | proved |
| C3.1 | M2 | `MPC.Controls.C3_1` | proved |
| C3.2 | M6 | `MPC.Controls.C3_2` | proved |
| C4.1 | M3 | `MPC.Controls.C4_1` | proved |
| C4.2 | M3 | `MPC.Controls.C4_2` | proved |
| C5.1 | M7 | `MPC.Controls.C5_1` | proved |
| C5.2 | M7 | `MPC.Controls.C5_2` | proved |
| C5.3 | M7 | `MPC.Controls.C5_3` | proved |
| C6.1 | M8 | `MPC.Controls.C6_1` (both costs) | proved |

C1.2–C1.4, C5.3 and parts of C1.1/C2.1 use `decide` on `Finset` computations (allowed by spec
§10, revision 7); `native_decide` is not used.
