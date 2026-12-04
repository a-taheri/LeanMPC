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
- **Non-deterministic and stochastic systems.** The successor of a state is any element of a set
  (`NDProblem`). A plan is a list of feedback laws, and admissibility and cost bounds hold for
  every successor; the same notions are proved equivalent to statements over all trajectories
  (`admissible_iff`, `costLe_iff`). For every closed-loop sequence: recursive feasibility and
  constraint satisfaction (also for disturbances that do not vanish at the origin), decrease of the
  worst-case cost bound and convergence of the stage cost (for uncertainty that vanishes at the
  origin), and, for a disturbance that does not vanish, the practical versions: the accumulated
  stage cost over `T` steps is at most `c₀ + T δ`, and the stage cost is at most `δ + ε` at
  infinitely many times. A stochastic system whose disturbance lies in a set almost surely
  (`StochProblem`) is treated through the non-deterministic problem with successor sets
  `f x u '' S`, and the guarantees hold almost surely. Examples: the uncertain double integrator
  with a plant in a polytope that changes at every step, and a scalar system with an additive
  disturbance.
- **Expected cost** (`Chain.lean`, `StochasticExpected.lean`). For a disturbance with law `ν`,
  independent of the past, the expected cost of a plan of feedback laws, the terminal conditions in
  expectation with a slack `δ`, and, for every solver that does not anticipate the disturbance:
  the expected accumulated stage cost over `T` steps is at most the expected cost of the initial
  plan plus `T δ`; for `δ = 0` the stage cost converges to zero almost surely. The measurability
  of the stage cost and of the expected cost of the shifted plan is a hypothesis. Example
  (`ExpectedCost`): a scalar system with a disturbance `±1`, with the slack `2` instead of the
  worst-case slack `3`, and a closed loop for which all hypotheses are verified.
- **Chance constraints** (`ChanceConstraint.lean`). Linear system `x⁺ = A x + B u + w` with an
  unbounded random disturbance, and constraints `C x + E u ≤ b` that must hold at every time with
  probability at least `1 - p j` (row `j`). Tube controller with indirect feedback (the approach of
  Hewing, Wabersich and Zeilinger, [arXiv:1812.06860](https://arxiv.org/abs/1812.06860)): a
  deterministic controller drives the nominal system `z⁺ = A z + B v` under the constraints
  tightened by `ρ`, and the system receives `u = v + K (x - z)`. The nominal trajectory satisfies
  the tightened constraints at all times (recursive feasibility of the deterministic controller,
  `nominal_constraint`). The probabilistic reachable set of the error comes from the second
  moments of the disturbance (independent, mean zero, `E (g ⬝ w)² ≤ gᵀ Ξ g`): if
  `(A + B K) Θ (A + B K)ᵀ + Ξ ≤ Θ`, every `ρ j > 0` with `(G j)ᵀ Θ (G j) ≤ p j ρ j²` gives the
  probability `1 - p j` (`chance_constraint`, `chance_constraint_of_run`; Chebyshev bound, valid for
  every distribution with these moments). Example (`ChanceConstraint`): a scalar system whose
  tightened design is certified by `certify.py` (`ScalarTube`), with the probabilities `9/10`, `4/5`
  and `4/5`.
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
lake env lean scripts/AxiomsNonDet.lean
```

| Command | What it does | Expected result |
|---|---|---|
| `lake exe cache get` | downloads the compiled mathlib into `.lake/` | about 7 GB on disk |
| `lake build` | checks every file of the library | last line `Build completed successfully`, no `error:` |
| `lake env lean scripts/Axioms.lean` | prints the axioms of the main theorems | every list is `[propext, Classical.choice, Quot.sound]` |
| `lake env lean scripts/AxiomsContinuous.lean` | the same for the continuous-time theorems | the same list |
| `lake env lean scripts/AxiomsNonDet.lean` | the same for the non-deterministic and stochastic theorems | the same list |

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
| `LeanMPC/NonDeterministic.lean` | `NDProblem`: set-valued successors, plans of feedback laws, robust terminal conditions, closed-loop guarantees for every realization |
| `LeanMPC/Stochastic.lean` | `StochProblem`: disturbances in a set almost surely, guarantees almost surely |
| `LeanMPC/Chain.lean` | a drift inequality in expectation for a state process driven by independent noise; non-anticipativity (`indepFun_of_adapted`, `indepFun_of_past`) |
| `LeanMPC/StochasticExpected.lean` | `expCost`, `ExpTerminalLaw`, `ExpRun`: expected cost of the closed loop |
| `LeanMPC/ChanceConstraint.lean` | `tighten`, `TubeLoop`, `NoiseBound`, probabilistic reachable sets from second moments, chance constraints of the tube controller |
| `LeanMPC/Examples/` | double integrator, two masses, uncertain double integrator (generated), scalar nonlinear system, four-state horizon example, continuous-time double integrator, uncertain double integrator with a plant that changes at every step (`UncertainRobust`), scalar system with an additive disturbance (`AdditiveDisturbance`), the same system with a random disturbance and expected cost (`ExpectedCost`), a scalar design with a certified tightened constraint set (`ScalarTube`, generated) and its chance constraints (`ChanceConstraint`) |
| `scripts/` | `certify.py`, the designs (`designs/*.json`), and the axiom checks |

## What has to be trusted

The Lean kernel, the compiled mathlib that `lake exe cache get` downloads, and the three standard
axioms. You also have to **read the definitions and the theorem statements**: the kernel checks
proofs, not the intent of a definition. For a generated design, read the `design` definition and
the statements in the generated file; nothing ties it to the JSON file except reading both. The
proofs, the floating-point computations and the tactics are not trusted.

## Not in the library

Stability in the sense of Lyapunov, chance constraints that are joint over several rows or over a
time interval (each row is treated at each time), chance constraints with a nominal state that is
re-initialized from the measurement (the nominal trajectory is deterministic), convergence of the
state to a set around the origin under persistent disturbances (only the stage cost is treated: its
accumulated value and how often it is small; a bound on the state would need bounds on the optimal
value function, which an arbitrary solver does not give), measurability of the optimal value
function of a given problem (it is a hypothesis of the expected-cost theorem), output feedback,
certificates for nonlinear terminal ingredients, and the correctness of a numerical solver.

## License and citation

TODO: add a license (Apache-2.0 is common for Lean projects) and a citation once the paper is public.
