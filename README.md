# LeanMPC — machine-checked model predictive control in Lean 4

A Lean 4 library for model predictive control (MPC). It contains

1. definitions of the MPC problem over arbitrary state and input types,
2. the closed-loop guarantees (recursive feasibility, constraint satisfaction, cost decrease,
   convergence of the stage cost) for every solver that returns an admissible input sequence
   costing at most a tolerance more than the shifted one,
3. the proof that the weak terminal condition is necessary and sufficient for the shift
   property at every horizon (after the first input of every admissible input sequence, an
   admissible input sequence with a cost smaller by the first stage cost exists, up to every
   positive margin),
4. exact certificates of the terminal ingredients of linear-quadratic designs, with the largest
   admissible level of the ellipsoidal terminal set,
5. a Python script that computes such a certificate and writes a Lean file that `lake build`
   checks.

Lean `v4.36.0`, mathlib `v4.36.0`. No `sorry`, no `native_decide`. Every main theorem depends
only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Layout

| File | Content |
|---|---|
| `LeanMPC/Basic.lean` | `Problem`, input sequences as lists, `Admissible`, `final`, `cost`, `Feasible`, `value`, the lemmas `admissible_snoc` and `cost_snoc` on appending an input |
| `LeanMPC/ClosedLoop.lean` | `TerminalLaw` (terminal conditions), `shift`, `Run` (closed-loop sequence with tolerances), Theorem 1 and Corollary 1 of the paper |
| `LeanMPC/Necessity.lean` | `ShiftProperty`, `TerminalCondition`, Theorem 2 of the paper, and the statements for feasibility alone |
| `LeanMPC/Quadratic.lean` | quadratic forms, factor certificates, the exact inclusion of an ellipsoid in a half-space |
| `LeanMPC/LinearQuadratic.lean` | `LQ` (linear-quadratic design), `LQ.Certificate`, Theorem 3 of the paper |
| `LeanMPC/Polytopic.lean` | terminal conditions for every plant in a polytope, from the decrease condition at its vertices (`quad_sum_le`, `LQ.terminalLaw_of_vertices`) |
| `LeanMPC/Examples/DoubleIntegrator.lean` | generated: double integrator, `n = 2` |
| `LeanMPC/Examples/TwoMass.lean` | generated: two coupled masses, `n = 4` |
| `LeanMPC/Examples/UncertainDoubleIntegrator.lean` | generated: double integrator with an input gain known up to 10 percent, two vertex plants |
| `LeanMPC/Examples/ScalarNonlinear.lean` | a scalar nonlinear design, written by hand |
| `LeanMPC/Examples/HorizonGap.lean` | a four-state system with the shift property at horizon two and not at horizon one |
| `scripts/certify.py` | certificate generator, Python standard library only |
| `scripts/designs/*.json` | the designs, and `*.certificate.json` with all numbers of the certificates |
| `scripts/Axioms.lean` | prints the axioms of the main theorems |

## Paper and library

| Paper | Lean |
|---|---|
| admissible input sequence, cost `J_N`, feasible set `X_N`, value `V_N` | `Problem.Admissible`, `Problem.cost`, `Problem.Feasible`, `Problem.value` |
| terminal conditions (4)-(6) | `Problem.TerminalLaw` |
| shifted sequence (7) | `Problem.shift` |
| Definition 1, closed-loop sequence | `Problem.Run` |
| Theorem 1(a) | `Run.admissible`, `Run.constraint`, `Run.mem_feasible` |
| Theorem 1(b) | `Run.cost_step` |
| Theorem 1(c) | `Run.sum_stage_le`, and `Run.sum_stage_le_of_const` for a constant tolerance |
| Theorem 1(d) | `Run.summable_stage`, `Run.tsum_stage_le`, `Run.tendsto_stage`, `Run.tendsto_of_le_stage` |
| the hypotheses of Theorem 1 can be met together | `exists_run`, `exists_run_admissible`, `Xf_subset_feasible` |
| Corollary 1(a) | `value_next_le`, `value_decrease` |
| Corollary 1(b) | `feasible_subset_succ`, `value_succ_le` |
| Definition 2, shift property | `Problem.ShiftProperty` |
| Definition 3, weak terminal condition | `Problem.TerminalCondition` |
| Theorem 2(a) | `shiftProperty_succ` |
| Theorem 2(b) | `shiftProperty_one_iff` |
| Theorem 2(c) | `terminalCondition_iff_forall`, `TerminalLaw.terminalCondition` |
| feasibility alone | `stronglyFeasible_succ`, `stronglyFeasible_one_iff`, `invariantOnReach_iff_forall` |
| the implication of Theorem 2(a) cannot be reversed | `Examples.HorizonGap.horizon_gap` |
| Definition 4, certificate | `LQ.Certificate` |
| factorization certifies a nonnegative quadratic form | `quad_nonneg_of_factor` |
| Theorem 3(a) | `LQ.Certificate.terminalLaw` |
| Theorem 3(b) | `LQ.Certificate.exists_violation`, `LQ.Certificate.level_maximal` |
| largest level, eq. (11) | `LQ.Certificate.level_maximal_of_tight`, `LQ.Certificate.isGreatest_level` |
| convergence of the state for linear-quadratic designs | `LQ.Certificate.tendsto_zero` |
| value inequality under the shift property | `ShiftProperty.value_next_le` |
| Remark 1, terminal conditions for every plant in a polytope | `LQ.terminalLaw_of_vertices` |

The Lean statements do not fix the length of the input sequences of a `Run`, hence they also
cover a horizon that changes with time. `Run.mem_feasible` adds the hypothesis that all
sequences have length `N`.

## Build

Needed: git, elan (the version manager of Lean), about 7 GB of free disk space, an internet
connection for the first build, and 8 GB of memory or more.

**1. Install git and elan.** Git: https://git-scm.com. Elan, with the commands of the official
page https://lean-lang.org/install/manual/ (read on 2026-11-22):

- Linux and macOS:
  ```
  curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
  ```
- Windows:
  ```
  curl -O --location https://elan.lean-lang.org/elan-init.ps1
  powershell -ExecutionPolicy Bypass -f elan-init.ps1
  ```

Open a new terminal afterwards. Lean itself does not have to be installed by hand: the file
`lean-toolchain` makes elan download Lean `v4.36.0` at the first call of `lake`.

**2. Open a terminal in this folder**, the one that contains `lakefile.toml`, and run

```
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```

| Command | What it does | What to expect |
|---|---|---|
| `lake exe cache get` | fetches mathlib and its dependencies at the revisions fixed in `lake-manifest.json` and downloads the compiled mathlib into `.lake/` | about 7 GB on disk, the time depends on the connection |
| `lake build` | checks every file of the library | the last line is `Build completed successfully`, exit code 0. A proof that does not hold gives lines with `error:` and a nonzero exit code |
| `lake env lean scripts/Axioms.lean` | prints the axioms on which each of the 42 main theorems depends | every list is `[propext, Classical.choice, Quot.sound]`. One list is broken over three lines, hence 44 lines |

The compiled mathlib is a download of about 0.4 GB, which unpacks to about 7 GB. Measured on
2026-11-22 on a laptop with 16 GB of memory, from an empty folder and with that download
already done: 15 minutes for the first command, 6 minutes for `lake build` (between 16 and 138
seconds per file), half a minute for the last command. With little free memory the last command
took several minutes.

The files import only the mathlib modules that they use. `import Mathlib` loads all of mathlib
and needs several gigabytes of free memory.

The build prints one warning per imported mathlib module ("designed for use with the module
system"). The files of this library are not modules. The warning does not affect the result.

To see that the check is not empty, change one number of a design and build again. Example:
in `LeanMPC/Examples/DoubleIntegrator.lean` replace the level `α := (2655/986)` by `α := 3`,
which is larger than the largest admissible level. `lake build` then fails with `error:`
lines in that file. Undo the change afterwards.

If something goes wrong:

- `error: no default toolchain configured`: the terminal is not in this folder. Change to the
  folder that contains `lakefile.toml`. `elan default stable` is not needed.
- `lake` is not found: open a new terminal, so that the path set by the elan installer is read.
- `lake build` starts to compile mathlib itself (thousands of files): stop it and run
  `lake exe cache get` first.

## Certify a design

Write the design as JSON (see `scripts/designs/double_integrator.json`). All numbers are
rationals in strings. Then

```
python scripts/certify.py scripts/designs/double_integrator.json
lake build
```

The script writes `LeanMPC/Examples/<name>.lean` and
`scripts/designs/<stem>.certificate.json`. Add `import LeanMPC.Examples.<name>` to
`LeanMPC.lean` for a new design. If `lake build` passes, the design has the guarantees of
`closed_loop`, `level_maximal`, `level_isGreatest` and `tendsto_zero` in the generated file.
`tendsto_zero` is emitted only when `Q - μ I` is positive semidefinite for some `μ > 0`.

How the script works: a Riccati iteration in floating point proposes the terminal gain `K`,
which is rounded to rationals (`gain_denominator`). The terminal weight `P` is the exact
solution of the Lyapunov equation `P = A_K' P A_K + (1 + margin)(Q + K' R K)`, rounded to the
smallest power of ten as denominator for which the exact checks pass (or to
`weight_denominator`). The factorizations, the vectors `w_j` and the level are computed in exact
rational arithmetic. Floating point is used only to propose `K`.

A design may list vertex plants under the key `"vertices"` (see
`scripts/designs/uncertain_double_integrator.json`). The script then doubles the margin until the
decrease condition holds at every vertex with the same `K`, `P` and level, and the generated file
contains `terminalLaw_polytope`: the terminal conditions hold for every convex combination of
the vertex plants. This certifies the terminal ingredients only. Recursive feasibility for an
uncertain plant needs a robust controller, which the library does not contain.

## What has to be trusted

- The Lean kernel, the toolchain installed by elan, and the three axioms.
- The compiled mathlib that `lake exe cache get` downloads. It is not re-checked on the user's
  machine. An independent check would be to build mathlib from source or to run `lean4checker`.
- The definitions and statements, which have to be read: the kernel checks proofs, not the
  intent of a definition. The definitions are in `Basic.lean`, the first part of
  `ClosedLoop.lean`, the first part of `Necessity.lean` and the first part of
  `LinearQuadratic.lean`. They use mathlib notions such as `Matrix.mulVec`, `dotProduct`,
  `tsum`, `Summable`, `Filter.Tendsto` and `sInf`. Two conventions matter: `∑'` is zero for a
  series that is not summable (hence `Run.summable_stage` next to `Run.tsum_stage_le`), and
  `Problem.value` is a real number that is meaningful only where an admissible input sequence
  exists and the cost is bounded below, which the statements on it assume.
- For a design, the `design` definition and the statements of the theorems in the generated
  file, since `certify.py` writes both. Nothing ties the generated `design` to the JSON file
  except reading them.

Not trusted: the proofs in the generated file, floating-point arithmetic, the tactics. The
kernel checks the proof terms, and the build fails when a certificate is wrong. An error of
`certify.py` that changes the design or weakens an emitted statement is not caught by the
build.

## Not in the library

Stability in the sense of Lyapunov, disturbances and robust or stochastic controllers,
certificates for nonlinear terminal ingredients, and the correctness of a numerical solver.
