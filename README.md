# LeanMPC

LeanMPC is the first library that formalises model predictive control (MPC) theory in the Lean 4
proof assistant, with Mathlib. It treats deterministic discrete-time systems with general
constraints and needs no continuity, compactness or attainment assumptions. It characterises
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
curl -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1
```

Then open a new terminal.

## Build

LeanMPC has 23 modules and builds with Lean 4.36.0 and Mathlib 4.36.0.

```sh
git clone https://github.com/AliTaheri2002/LeanMPC.git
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

Lean declarations of the results of the paper.

| Result | Lean declarations |
|---|---|
| Lemma 1 | `rung_succ_right`, `rung_shift`, `trueRungs_isUpSet`, `rung_iff_shiftProp`, `rung_zero_iff_wtc`, `rung_diag_iff`, `wtc_of_terminalLaw`, `terminalLaw_of_wtc_of_attained` |
| Theorem 1 | `profile_admissible`, `trueRungs_eq_ofProfile`, `ofProfile_profileOf`, `profileOf_ofProfile`, `realisation`, `rung_implication_iff`, `onsetS_le_onsetT`, `onset_pair_realised`, `onsetS_of_unique`, `Digraph.wtc_iff_terminalLaw`, `E1.trueRungs`, `E1.onsets` |
| Fig. 1 | `fig1`, `Fig1.profileOf_zero`, `Fig1.profileOf_one`, `Fig1.profileOf_ge_two` |
| Theorem 2 | `committed_iff`, `warm_descent`, `warm_summable`, `warm_exists`, `committed_converse`, `rung_committed_mono`, `rep_one_iff`, `rep_full_iff` |
| Theorem 3 | `shiftProp_iff_value_le`, `value_succ_le_of_value_le`, `shiftProp_mono`, `rung_zero_iff_wtc'`, `shiftProp_of_wtc`, `wtc_one_iff_forall_shiftProp`, `value_mono_of_terminalLaw`, `value_le_Vf_of_terminalLaw` |
| Section 5 | `strongFeasible_iff_reach`, `feasible_mono_iff_controlInvariant`, `fourState`, `Controls.C1_2` |
| Example 1 | `Example1.f_one_notMem`, `Example1.classical_fails`, `Example1.reach_eq`, `Example1.wtc_one`, `Example1.shiftProp_Icc`, `Example1.shift_zero_margin`, `Example1.feasible_one_eq`, `Example1.feasible_two_eq`, `Example1.feasible_one_subset_two`, `Example1.three_quarters` |
| Section 6 | `terminalLaw_of_wtc_of_attained_needs_maps`, `cl_iff_exists_terminalLaw_needs_maps` |
