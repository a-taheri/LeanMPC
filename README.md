# LeanMPC

Machine-checked model predictive control (MPC) in [Lean 4](https://lean-lang.org). The Lean kernel
checks the proofs, and exact rational certificates replace floating-point checks of a design.

## What it contains

- **MPC problem** over arbitrary state and input types: constraints, input sequences, cost,
  terminal conditions, and the shifted sequence.
- **Closed-loop guarantees** (recursive feasibility, constraint satisfaction, cost decrease,
  convergence of the stage cost) for every solver that returns an admissible input sequence
  costing at most a tolerance more than the shifted one. No continuity, compactness or
  minimizer is assumed.
- **Necessity:** the weak terminal condition is necessary and sufficient for the shift property
  at every horizon.
- **Exact certificates** of the terminal ingredients of linear-quadratic designs (polyhedral
  constraints, ellipsoidal terminal set), with the largest admissible level and the constraint
  that limits it. Terminal conditions for every plant in a polytope.
- **Continuous-time systems** with piecewise constant inputs (sampled data): the constraints hold
  at every time `t ≥ 0`, not only at the sampling instants.
- **`scripts/certify.py`**: computes a certificate and writes a Lean file that `lake build` checks.

Lean `v4.36.0`, mathlib `v4.36.0`. No `sorry`, no `native_decide`. Every main theorem depends only
on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Quick start

You need [git](https://git-scm.com), [elan](https://lean-lang.org/install/manual/) (the version
manager of Lean), about 7 GB of free disk space, and an internet connection for the first build.
Lean itself is installed automatically: `lean-toolchain` makes elan download Lean `v4.36.0`.

Open a terminal in the folder that contains `lakefile.toml` (open a **new** terminal after
installing elan, so that `lake` is found), and run:

```
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
lake env lean scripts/AxiomsContinuous.lean
```

| Command | What it does | Expected result |
|---|---|---|
| `lake exe cache get` | downloads the compiled mathlib into `.lake/` | about 7 GB on disk |
| `lake build` | checks every file of the library | last line `Build completed successfully`, no `error:` |
| `lake env lean scripts/Axioms.lean` | prints the axioms of the main theorems | every list is `[propext, Classical.choice, Quot.sound]` |
| `lake env lean scripts/AxiomsContinuous.lean` | the same for the continuous-time theorems | the same list |

Do not skip `lake exe cache get`: without it `lake build` compiles mathlib itself, which takes
hours. The build prints one warning per imported mathlib module ("designed for use with the module
system"); it does not affect the result.

To see that the check is not empty, change the level `α := (2655/986)` in
`LeanMPC/Examples/DoubleIntegrator.lean` to `α := 3` and run `lake build`: it fails with `error:`
lines. Undo the change afterwards.

## Certify your own design

Write the design as JSON (see `scripts/designs/double_integrator.json`; all numbers are rationals
written as strings). Python 3 with the standard library is enough.

```
python scripts/certify.py scripts/designs/my_design.json
lake build
```

The script writes `LeanMPC/Examples/<name>.lean` and `scripts/designs/my_design.certificate.json`.
Add `import LeanMPC.Examples.<name>` to `LeanMPC.lean`. If `lake build` passes, the design has the
terminal conditions, the closed-loop guarantees and the largest terminal level stated in the
generated file. A floating-point Riccati iteration only proposes the gain `K`; every number of the
certificate is computed in exact rational arithmetic and checked by the kernel.

For a nonlinear design, instantiate `Problem`, prove `TerminalLaw` by hand (see
`LeanMPC/Examples/ScalarNonlinear.lean`), and apply the general theorems.

## Layout

| Path | Content |
|---|---|
| `LeanMPC/Basic.lean` | `Problem`, `Admissible`, `cost`, `Feasible`, `value` |
| `LeanMPC/ClosedLoop.lean` | terminal conditions, shifted sequence, closed-loop sequences `Run`, the main theorems |
| `LeanMPC/Necessity.lean` | shift property, weak terminal condition |
| `LeanMPC/Quadratic.lean`, `LinearQuadratic.lean`, `Polytopic.lean` | quadratic forms, linear-quadratic designs and their certificates, polytope of plants |
| `LeanMPC/ContinuousTime.lean`, `ContinuousTimeRun.lean` | flows, the sampled problem, constraints at every time |
| `LeanMPC/Examples/` | double integrator, two masses, uncertain double integrator (generated), scalar nonlinear system, four-state horizon example, continuous-time double integrator |
| `scripts/` | `certify.py`, the designs (`designs/*.json`), and the axiom checks |

## What has to be trusted

The Lean kernel, the compiled mathlib that `lake exe cache get` downloads, and the three standard
axioms. You also have to **read the definitions and the theorem statements**: the kernel checks
proofs, not the intent of a definition. For a generated design, read the `design` definition and
the statements in the generated file; nothing ties it to the JSON file except reading both. The
proofs, the floating-point computations and the tactics are not trusted.

## Not in the library

Stability in the sense of Lyapunov, disturbances and robust or stochastic controllers, output
feedback, certificates for nonlinear terminal ingredients, and the correctness of a numerical
solver.

## License and citation

TODO: add a license (Apache-2.0 is common for Lean projects) and a citation once the paper is public.