# Rethinking Terminal Conditions in Model Predictive Control with Lean Verification

[![Lean](https://img.shields.io/badge/Lean-4.36.0-blue)](https://lean-lang.org)
[![Mathlib](https://img.shields.io/badge/Mathlib-4.36.0-green)](https://github.com/leanprover-community/mathlib4)
[![arXiv](https://img.shields.io/badge/arXiv-2612.39465-b31b1b)](https://arxiv.org/abs/2612.39465)

[Arash Bahari Kordabad](https://mpi-sws.org/people/arashbk), [Rupak Majumdar](https://mpi-sws.org/people/rupak), [Sadegh Soudjani](https://mpi-sws.org/people/sadegh), [Ali Taheri](https://mpi-sws.org/people/ataheri)

Max Planck Institute for Software Systems

-----
![The agentic pipeline that formalized the MPC theory](docs/images/pipeline.png)

LeanMPC is the first library that formalizes model predictive control (MPC) theory in the Lean 4
proof assistant, with Mathlib. It treats deterministic discrete-time systems with general
constraints and needs no continuity, compactness or attainment assumptions. It characterizes
exactly when recursive feasibility and cost descent hold, for standard MPC and for MPC that commits
inputs of its previous plan. Every result is checked by the Lean kernel from the definitions up.
The library was produced by an agentic pipeline from a statements-only specification, under the
supervision of the authors. The specification, the agents and the Lean kernel together form a
process in which further results of MPC, and of control theory more generally, can be stated,
proved and checked in the same way.

## Installation

LeanMPC needs only `git` and `elan`, the Lean version manager. Elan installs the Lean version fixed
in `lean-toolchain`, and Lake, the build tool of Lean, downloads Mathlib and its dependencies at the
versions fixed in `lake-manifest.json`. Nothing else has to be installed.

On Linux and macOS, install elan with

```sh
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

and on Windows with

```sh
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1
```

Then open a new terminal.

## Build

LeanMPC has 13 modules and builds with Lean 4.36.0 and Mathlib 4.36.0.

```sh
git clone https://github.com/a-taheri/LeanMPC.git
cd LeanMPC
lake exe cache get
lake build
```

`lake exe cache get` downloads the compiled Mathlib files. Without it, `lake build` compiles all of
Mathlib, which is very slow.

## Audit

```sh
lake env lean scripts/Audit.lean
```

The audit script checks that the declarations that state results, and all declarations on which
they depend, use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The sources
contain no `sorry` and no `native_decide`.

## Results

Lean declarations of the results of the paper. The Lean names keep the earlier name shift property
for the feasible descent property $F_N$, so $F_N$ is `ShiftProp` and its onset $N_F$ is `onsetS`.

| Result | Lean declarations |
|---|---|
| Lemma 1 | `rung_succ_right`, `rung_shift`, `trueRungs_isUpSet`, `rung_iff_shiftProp`, `rung_zero_iff_wtc`, `rung_diag_iff`, `wtc_of_terminalLaw`, `terminalLaw_of_wtc_of_attained`, `terminalLaw_of_wtc_of_finite` |
| Theorem 1 | `profile_admissible`, `trueRungs_eq_ofProfile`, `ofProfile_profileOf`, `profileOf_ofProfile`, `realisation`, `rung_implication_iff`, `onsetS_le_onsetT`, `onsetS_eq_one_iff`, `shiftProp_iff_onsetS_le`, `wtc_iff_onsetT_le`, `onset_pair_realised`, `onsetS_of_unique`, `Digraph.wtc_iff_terminalLaw`, `E1.trueRungs`, `E1.onsets`, `E1.no_terminalLaw`, `E1.feasibleSets` |
| Fig. 1 | `fig1`, `Fig1.profileOf_zero`, `Fig1.profileOf_one`, `Fig1.profileOf_ge_two` |
| Theorem 2 | `shiftProp_iff_value_le`, `value_succ_le_of_value_le`, `value_succ_le_of_shiftProp`, `shiftProp_mono`, `rung_zero_iff_wtc'`, `shiftProp_of_wtc`, `value_one_le_iff_wtc`, `wtc_one_iff_forall_shiftProp`, `value_mono_of_terminalLaw`, `value_le_Vf_of_terminalLaw` |
| Example 1 | `Example1.f_one_notMem`, `Example1.classical_fails`, `Example1.reach_eq`, `Example1.wtc_one`, `Example1.shiftProp_Icc`, `Example1.shift_zero_margin`, `Example1.feasible_one_eq`, `Example1.feasible_two_eq`, `Example1.feasible_one_subset_two`, `Example1.three_quarters` |
| Section 3 | `strongFeasible_iff_reach`, `feasible_mono_iff_controlInvariant`, `fourState`, `Controls.C1_2` |
| Theorem 3 | `committed_iff`, `warm_descent`, `warm_summable`, `warm_exists`, `value_bot_lt_of_nonneg`, `value_bot_lt_of_finite`, `committed_converse`, `rung_committed_mono`, `rep_one_iff`, `rep_full_iff`, `Controls.C2_1` |
| Section 5 | `terminalLaw_of_wtc_of_attained_needs_maps`, `cl_iff_exists_terminalLaw`, `cl_iff_exists_terminalLaw_needs_maps` |

## Agents

The folder `agents` sets up the four agents of the pipeline with Claude Code in VS Code. The
manager is the main conversation, and its role is in `CLAUDE.md`. The prover, the reviewer and the
explainer are subagents, one file each in `.claude/agents`. The manager writes the prompt of each
milestone for the prover and the reviewer, and the role files fix what each agent may do. The
reviewer has no tool that changes files, and no agent fixes its model, so all four run on the model
of the conversation.

With small changes to their prompts, the agents can also be used for problems outside MPC.

### Step 1 — Configure the agents

Install VS Code with the Lean 4 and Claude Code extensions, and copy `CLAUDE.md`, `SPEC.md` and
the folder `.claude` from `agents` to the root of a Lean project with Mathlib.

![The agent files in a project, with the role of the prover](docs/images/1.png)

### Step 2 — Define the specification

Write your definitions and statements in `SPEC.md`, without proofs. The example in `SPEC.md` is
Theorem 2(a).

![SPEC.md with Theorem 2(a) as example](docs/images/2.png)

### Step 3 — Plan the milestones

Open Claude Code and ask the manager to plan the milestones.

![The first prompt to the manager](docs/images/3.png)

### Step 4 — Review and approve the plan

The manager splits the specification into milestones and waits for your approval.

![The plan of the manager](docs/images/4.png)

### Step 5 — Run the pipeline

For each milestone the manager calls the prover and the reviewer, runs the build and the audit,
and reports to you. With the example in `SPEC.md`, the manager called the prover for three
milestones, the reviewer for two and the explainer once, and the build and the audit passed.

![The agents called in the run](docs/images/5.png)

### Step 6 — Read the proofs in `docs/PROOFS.md`

After the last milestone the explainer writes `docs/PROOFS.md`, which gives each result with its
Lean name and its proof in ordinary mathematical language.

![Theorem 2(a) in docs/PROOFS.md](docs/images/6.png)

## Citation
```bibtex
@misc{baharikordabad2026rethinking,
  title         = {Rethinking Terminal Conditions in Model Predictive Control with Lean Verification},
  author        = {Bahari Kordabad, Arash and Majumdar, Rupak and Soudjani, Sadegh and Taheri, Ali},
  year          = {2026},
  eprint        = {2612.39465},
  archivePrefix = {arXiv},
  primaryClass  = {eess.SY}
```

## Contact

For questions, contact Ali Taheri at ataheri@mpi-sws.org.
