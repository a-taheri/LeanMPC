# LeanMPCTheorems

Six theorems on model predictive control (MPC), with complete proofs and a formalisation in
Lean 4 with Mathlib.

| File | Content |
|---|---|
| [`MPC_Six_Theorems_Statements.md`](MPC_Six_Theorems_Statements.md) | definitions, statements and worked examples |
| [`MPC_Six_Theorems_with_Proofs.md`](MPC_Six_Theorems_with_Proofs.md) | the six theorems with complete proofs |
| [`LeanMPCTheorems/`](LeanMPCTheorems) | the Lean 4 formalisation |
| [`docs/THEOREM_INDEX.md`](docs/THEOREM_INDEX.md) | for every lemma, theorem and example: its Lean declaration, file and line |
| [`MPC_Six_Theorems_Lean_Spec.md`](MPC_Six_Theorems_Lean_Spec.md) | the statements-only specification from which the Lean development was written |
| [`CLAUDE.md`](CLAUDE.md) | working rules and task plan (milestones M1–M9) of the agents |
| `docs/REVIEW_M1_M2.md` … `docs/REVIEW_M9_FINAL.md` | the reviewer agent's review of every task |
| [`docs/THEOREM_MAP.md`](docs/THEOREM_MAP.md) | the full map kept during the development: notes on every Lean statement, amendments and coverage of the specification, record of the reviews |
| [`docs/VALIDATION.md`](docs/VALIDATION.md) | a build from a clean copy and the full output of the checks |
| [`scripts/`](scripts) | the checks: `Audit.lean`, `check_items.py`, `map_allowlist.txt` |

## The six theorems

The setting is the abstract optimal-control problem `P = (X, U, f, Z, ℓ, V_f, X_f)` of Section 2
of *LeanMPC: Machine-Checked Model Predictive Control in Lean*. The state and input sets are
arbitrary, and there are no topology, compactness or sign assumptions. Optimal values are infima
in the extended reals.

1. **Completeness of the horizon conditions.** The "rungs" `Λ(a,b)` (`V_{a+1} ≤ V_a` on the
   states reachable in `b` steps) form an up-set of `Ω = {(a,N) : a ≤ N}`. Every up-set arises
   from a finite digraph problem, so no implication between rungs holds beyond the order of `Ω`.
   The shift property and the weak terminal condition have onsets `N_S ≤ N_T`, and every
   admissible pair of onsets occurs; two states suffice for `N_S = 2`, `N_T = ∞`.
2. **MPC with committed inputs.** `Λ(a,b)` holds iff a plan that keeps `b − 1` inputs of the
   previous plan can always be re-optimised (`Rep_b(N)`). This gives recursive feasibility and
   cost descent for every ε-optimal solver, with an exact converse.
3. **Only reached terminal states matter.** The terminal set can be cut down to the reachable
   states. The weak terminal condition is the classical terminal condition on `X_f ∩ R`, and under
   attainment the largest terminal sets of the two conditions give the same feasible sets and
   values. Example 1 of the LeanMPC paper is analysed completely.
4. **Robust min-max MPC.** A robust Bellman equation, an exact condition for robust recursive
   feasibility with worst-case cost descent (`RS_N ⇔ Σ_N`, a condition on successor sets), and
   closed-loop guarantees.
5. **Exponential horizons and PSPACE.** For finite robust systems, robust strong feasibility
   holds at some horizon iff the feasible sets become constant, and then from horizon at most `2^n`
   on; dual-rail counters with `n` states need horizon `2^{n/2}`. Deciding whether it holds at some
   horizon is PSPACE-complete for robust systems and polynomial for nominal systems, where the
   Wielandt systems have onset `(n−1)² + 1`.
6. **Sampled-data MPC.** An exact condition for the sampled shift property `SH(T,δ)`, which
   passes to every longer horizon and to multiples of the sampling period, but not to fractions:
   in a rotation example, `SH(T,1)` holds for every `T ≥ 1`, while `SH(T,1/2)` fails for every
   `T` with `1/2 ≤ T < T_c`, where the threshold `T_c` can be made arbitrarily large.

## How the formalisation was developed

The formalisation was produced by three AI agents, and the author reviewed the work after every task.

- **Statements only.** The starting point is one file that contains the statements and no
  proofs: the specification `MPC_Six_Theorems_Lean_Spec.md`.
- **Manager agent.** It divides the work into tasks, the milestones M1–M9
  of `CLAUDE.md`, each covering one theorem or a group of related results with their examples. It
  controls the two other agents: it analyses the report of one agent, passes a comprehensive
  analysis of it to the other, and writes the prompts that tell both agents exactly what to do at
  each step.
- **Prover agent.** For each task it writes the Lean proofs, runs Lean and fixes
  the errors.
- **Reviewer agent.** It reviews the proofs of each task and
  suggests corrections (`docs/REVIEW_*.md`). The corrections are applied in the next iteration,
  before the next task starts.
- **Author.** After each task the process stops, and the author checks the Lean code.

The prompts and outputs of one complete iteration will be published separately, so that readers
can see exactly how the agents work.

## Building

The Lean version is fixed by `lean-toolchain` (Lean `v4.36.0`, installed through
[elan](https://github.com/leanprover/elan)); Mathlib `v4.36.0` is pinned in `lakefile.toml` and
`lake-manifest.json`. From the project root:

```
lake exe cache get   # download Mathlib and its prebuilt files
lake build           # build the library
```

## Checking the result

```
lake env lean scripts/Audit.lean   # axiom audit and THEOREM_MAP coverage check
python scripts/check_items.py      # every item of the specification has its row in THEOREM_MAP
```

- **Axiom audit** (`scripts/Audit.lean`, first check). It collects, with `Lean.collectAxioms`, the
  axioms of the 116 declarations that state the results and the worked examples and of the 326
  definitions and auxiliary lemmas they use, and fails unless only `propext`, `Classical.choice`
  and `Quot.sound` occur. On success it prints
  `axiom audit passed: 116 endpoints and 326 supporting declarations use only propext, Classical.choice, Quot.sound`.
- **Coverage check** (`scripts/Audit.lean`, second check). Every declaration named in
  `docs/THEOREM_MAP.md` must be in the audit lists; every other word in its code spans must be in
  `scripts/map_allowlist.txt`.
- **Item check** (`scripts/check_items.py`, Python 3). The 112 rows of the endpoint tables and the
  22 rows of the coverage tables of `docs/THEOREM_MAP.md` must all be present, and no other row.
- The sources contain no `sorry`, no `axiom` declarations and no `native_decide`.

## Layout

| Module | Content |
|---|---|
| `LeanMPCTheorems/Basic/Problem.lean` | D0.1–D0.3: problems, plans, costs, values, reach sets |
| `LeanMPCTheorems/Basic/Lemma0.lean` | Lemma 0: splitting, Bellman equation, reach sets |
| `LeanMPCTheorems/Basic/Properties.lean` | D0.4–D0.8: terminal laws, `S_N`, `WTC_N`, special classes, closed-loop sequences |
| `LeanMPCTheorems/Ladder/Rungs.lean` | D1.1–D1.3 (rungs, `𝒯`, up-sets, profiles, onsets); Lemma 1.1 |
| `LeanMPCTheorems/Ladder/Profiles.lean` | Theorem 1.1 |
| `LeanMPCTheorems/Ladder/Realisation.lean` | Theorems 1.2, 1.3 and 1.4(iii) |
| `LeanMPCTheorems/Ladder/Onsets.lean` | Theorem 1.4 (i), (ii), (iv); Theorem 1.5 |
| `LeanMPCTheorems/Committed.lean` | D2; Theorem 2 |
| `LeanMPCTheorems/Terminal/Reached.lean` | D3; Theorems 3.1–3.5 |
| `LeanMPCTheorems/Terminal/Example1.lean` | Theorem 3.6 (Example 1) |
| `LeanMPCTheorems/Robust/Policies.lean` | D4 (robust problems, feedback policies, worst-case cost); Lemma 4.0 |
| `LeanMPCTheorems/Robust/MinMax.lean` | Theorems 4.1–4.5 |
| `LeanMPCTheorems/Robust/Finite.lean` | D5.1; Theorems 5.1, 5.3, 5.4a |
| `LeanMPCTheorems/Robust/Counter.lean` | D5.2; Theorem 5.2 |
| `LeanMPCTheorems/Robust/DualRail.lean` | D5.3; Theorem 5.4b |
| `LeanMPCTheorems/Robust/Nominal.lean` | Theorems 5.4c, 5.5(a), 5.5(b) |
| `LeanMPCTheorems/Sampled/System.lean` | D6.1–D6.3; Lemma 6.0 |
| `LeanMPCTheorems/Sampled/Shift.lean` | Theorems 6.1–6.3 and 6.5 |
| `LeanMPCTheorems/Sampled/Rotation.lean` | D6.4 (the rotation example); Theorem 6.4 |
| `LeanMPCTheorems/Controls.lean` | the worked examples C1.1–C6.1 |
| `LeanMPCTheorems.lean` | imports every module |

All declarations are in namespace `MPC`. The section "Notation in the Lean development" of
[`docs/THEOREM_INDEX.md`](docs/THEOREM_INDEX.md) explains how the notation of the statements is
written in Lean; [`docs/THEOREM_MAP.md`](docs/THEOREM_MAP.md) has a note on every Lean statement.
