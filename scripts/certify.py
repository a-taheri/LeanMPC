#!/usr/bin/env python3
"""Exact terminal certificates for linear-quadratic model predictive control designs.

Input: a design in JSON (see scripts/designs/). All numbers are rationals, written as strings
such as "1/2" or "-3".

    x+ = A x + B u,   constraints C x + E u <= b,   stage cost x'Qx + u'Ru

Output: a Lean file that defines the design with a terminal gain K, a terminal weight P and the
largest admissible level alpha of the terminal set {x : x'Px <= alpha}, together with an exact
certificate that `lake build` checks, and a JSON summary of all numbers.

Only the Python standard library is used. Floating-point numbers appear in one place, the
Riccati iteration that proposes the gain K, and the gain is rounded to rationals before it is
used. Every number that enters the certificate is computed in exact rational arithmetic.

    python scripts/certify.py scripts/designs/double_integrator.json

On invalid input the script prints `error: ...` and exits with status 1 without writing any file.
"""
from __future__ import annotations

import json
import math
import re
import sys
from fractions import Fraction as Fr
from pathlib import Path

# ----------------------------------------------------------------------------------------------
# exact linear algebra on lists of lists


def mat(rows):
    return [[Fr(v) for v in row] for row in rows]


def shape(A):
    return len(A), (len(A[0]) if A else 0)


def zeros(r, c):
    return [[Fr(0)] * c for _ in range(r)]


def eye(n):
    return [[Fr(int(i == j)) for j in range(n)] for i in range(n)]


def tr(A):
    r, c = shape(A)
    return [[A[i][j] for i in range(r)] for j in range(c)]


def mul(A, B):
    r, k = shape(A)
    k2, c = shape(B)
    assert k == k2, (shape(A), shape(B))
    return [[sum((A[i][t] * B[t][j] for t in range(k)), Fr(0)) for j in range(c)] for i in range(r)]


def add(A, B):
    if shape(A) != shape(B):
        raise ValueError(f"cannot add matrices of shapes {shape(A)} and {shape(B)}")
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def sub(A, B):
    if shape(A) != shape(B):
        raise ValueError(f"cannot subtract matrices of shapes {shape(A)} and {shape(B)}")
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def scale(s, A):
    return [[s * a for a in row] for row in A]


def dot(u, v):
    return sum((a * b for a, b in zip(u, v)), Fr(0))


def solve(A, rhs):
    """Solve A X = rhs exactly by Gauss-Jordan elimination. A is square and invertible."""
    n = len(A)
    c = len(rhs[0])
    T = [list(A[i]) + list(rhs[i]) for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if T[r][col] != 0), None)
        if piv is None:
            raise ValueError("singular matrix")
        T[col], T[piv] = T[piv], T[col]
        p = T[col][col]
        T[col] = [v / p for v in T[col]]
        for r in range(n):
            if r != col and T[r][col] != 0:
                fac = T[r][col]
                T[r] = [a - fac * b for a, b in zip(T[r], T[col])]
    return [row[n:n + c] for row in T]


def ldl(M):
    """Exact factorization M = L diag(d) L' of a symmetric positive semidefinite matrix,
    with L unit lower triangular. Returns None if M is not positive semidefinite."""
    n = len(M)
    if any(M[i][j] != M[j][i] for i in range(n) for j in range(n)):
        return None
    L = eye(n)
    d = [Fr(0)] * n
    for j in range(n):
        d[j] = M[j][j] - sum((L[j][k] ** 2 * d[k] for k in range(j)), Fr(0))
        if d[j] < 0:
            return None
        for i in range(j + 1, n):
            rest = M[i][j] - sum((L[i][k] * L[j][k] * d[k] for k in range(j)), Fr(0))
            if d[j] == 0:
                if rest != 0:
                    return None
                L[i][j] = Fr(0)
            else:
                L[i][j] = rest / d[j]
    assert mul(mul(L, [[d[i] if i == j else Fr(0) for j in range(n)] for i in range(n)]), tr(L)) == M
    return L, d


def rnd(x, den):
    """Nearest rational with denominator den."""
    return Fr(round(x * den), den)


# ----------------------------------------------------------------------------------------------
# design steps


def lqr_gain_float(A, B, Q, R, iters=20000, tol=1e-13):
    """Riccati iteration in floating point. Returns (K, converged) with u = K x.

    K is only a proposal: the exact checks of `certify` decide whether it is used."""
    n, m = shape(B)
    Af = [[float(v) for v in row] for row in A]
    Bf = [[float(v) for v in row] for row in B]
    Qf = [[float(v) for v in row] for row in Q]
    Rf = [[float(v) for v in row] for row in R]

    def fmul(X, Y):
        return [[sum(X[i][t] * Y[t][j] for t in range(len(Y))) for j in range(len(Y[0]))]
                for i in range(len(X))]

    def ftr(X):
        return [list(col) for col in zip(*X)]

    near_singular = []

    def fsolve(X, Y):
        k = len(X)
        scale = max(abs(v) for row in X for v in row)
        T = [list(X[i]) + list(Y[i]) for i in range(k)]
        for col in range(k):
            piv = max(range(col, k), key=lambda r: abs(T[r][col]))
            T[col], T[piv] = T[piv], T[col]
            p = T[col][col]
            if not math.isfinite(p):
                raise ZeroDivisionError("non-finite pivot")
            if abs(p) <= 1e-13 * scale:      # small relative to X: K is only a proposal, so only warn
                near_singular.append(col)
            T[col] = [v / p for v in T[col]]
            for r in range(k):
                if r != col:
                    fac = T[r][col]
                    T[r] = [a - fac * b for a, b in zip(T[r], T[col])]
        return [row[k:] for row in T]

    P = [row[:] for row in Qf]
    K = None
    converged = False
    for _ in range(iters):
        try:
            BtP = fmul(ftr(Bf), P)
            S = [[Rf[i][j] + v for j, v in enumerate(row)] for i, row in enumerate(fmul(BtP, Bf))]
            K = [[-v for v in row] for row in fsolve(S, fmul(BtP, Af))]
        except ZeroDivisionError:
            raise ValueError("R + B'PB is singular or not finite in the Riccati iteration; "
                             "give the gain K in the design file") from None
        AK = [[Af[i][j] + v for j, v in enumerate(row)] for i, row in enumerate(fmul(Bf, K))]
        KtRK = fmul(fmul(ftr(K), Rf), K)
        Pn = fmul(fmul(ftr(AK), P), AK)
        Pn = [[Qf[i][j] + KtRK[i][j] + Pn[i][j] for j in range(n)] for i in range(n)]
        if not all(math.isfinite(v) for row in Pn for v in row):
            raise ValueError("the Riccati iteration diverged; the pair (A, B) may not be "
                             "stabilizable. Give the gain K in the design file")
        err = max(abs(Pn[i][j] - P[i][j]) for i in range(n) for j in range(n))
        P = Pn
        if err < tol:
            converged = True
            break
    if near_singular:
        print("warning: R + B'PB is nearly singular in the Riccati iteration; the gain K is only a "
              "proposal and the exact checks below decide whether it is used", file=sys.stderr)
    return K, converged


def lyapunov_exact(AK, S):
    """Exact solution of P = AK' P AK + S."""
    n = len(AK)
    N = n * n
    lhs = zeros(N, N)
    rhs = [[S[i][j]] for i in range(n) for j in range(n)]
    for i in range(n):
        for j in range(n):
            row = i * n + j
            lhs[row][row] += 1
            for k in range(n):
                for l in range(n):
                    lhs[row][k * n + l] -= AK[k][i] * AK[l][j]
    sol = solve(lhs, rhs)
    P = [[sol[i * n + j][0] for j in range(n)] for i in range(n)]
    return [[(P[i][j] + P[j][i]) / 2 for j in range(n)] for i in range(n)]


def rational(name, value):
    """An exact rational from a JSON string or integer."""
    if isinstance(value, float):
        raise ValueError(f"{name} is a floating-point number; write it as a string such as \"1/10\"")
    try:
        return Fr(value)
    except (ValueError, TypeError, ZeroDivisionError):
        raise ValueError(f"{name} is not a rational number: {value!r}") from None


def parse_matrix(name, rows, nr=None, nc=None):
    """A matrix of rationals, with a clear error message for a wrong size."""
    if not isinstance(rows, list) or not rows or not all(isinstance(r, list) and r for r in rows):
        raise ValueError(f"{name} must be a nonempty list of nonempty rows")
    width = len(rows[0])
    if any(len(r) != width for r in rows):
        raise ValueError(f"{name} has rows of different lengths")
    if (nr is not None and len(rows) != nr) or (nc is not None and width != nc):
        raise ValueError(f"{name} must be a {nr if nr is not None else '?'}x"
                         f"{nc if nc is not None else '?'} matrix, but it is {len(rows)}x{width}")
    return [[rational(f"{name}[{i}][{j}]", v) for j, v in enumerate(r)] for i, r in enumerate(rows)]


def positive_integer(spec, key, default):
    if key not in spec:
        return default
    v = rational(key, spec[key])
    if v.denominator != 1 or v < 1:
        raise ValueError(f"{key} must be a positive integer, got {spec[key]!r}")
    return int(v)


def read_design(spec):
    """Validate a design file and return its exact data. Raises ValueError with a clear message."""
    for key in ("name", "A", "B", "Q", "R", "C", "E", "b"):
        if key not in spec:
            raise ValueError(f"the design file has no key {key!r}")
    name = spec["name"]
    if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
        raise ValueError("name must be a Lean identifier: letters, digits and underscores, "
                         "starting with a letter")
    A = parse_matrix("A", spec["A"])
    n = len(A)
    if shape(A) != (n, n):
        raise ValueError(f"A must be square, but it is {shape(A)[0]}x{shape(A)[1]}")
    B = parse_matrix("B", spec["B"], n)
    m = shape(B)[1]
    Q = parse_matrix("Q", spec["Q"], n, n)
    R = parse_matrix("R", spec["R"], m, m)
    for label, M in (("Q", Q), ("R", R)):
        if tr(M) != M:
            raise ValueError(f"{label} must be symmetric")
    if not isinstance(spec["b"], list) or not spec["b"]:
        raise ValueError("b must be a nonempty list")
    b = [rational(f"b[{i}]", v) for i, v in enumerate(spec["b"])]
    q = len(b)
    C = parse_matrix("C", spec["C"], q, n)
    E = parse_matrix("E", spec["E"], q, m)
    K = parse_matrix("K", spec["K"], m, n) if "K" in spec else None
    vertices = []
    for i, v in enumerate(spec.get("vertices", [])):
        if not isinstance(v, dict) or "A" not in v or "B" not in v:
            raise ValueError(f"vertices[{i}] must have the keys \"A\" and \"B\"")
        vertices.append((parse_matrix(f"vertices[{i}].A", v["A"], n, n),
                         parse_matrix(f"vertices[{i}].B", v["B"], n, m)))
    eta = rational("margin", spec.get("margin", "1/20"))
    if eta <= 0:
        raise ValueError("margin must be positive")
    return dict(name=name, A=A, B=B, Q=Q, R=R, C=C, E=E, b=b, K=K, vertices=vertices, eta=eta,
                gain_denominator=positive_integer(spec, "gain_denominator", 100),
                weight_denominator=positive_integer(spec, "weight_denominator", None))


def certify(spec):
    d = read_design(spec)
    A, B, Q, R, C, E, b = d["A"], d["B"], d["Q"], d["R"], d["C"], d["E"], d["b"]
    n, m = shape(B)
    q = len(b)
    if any(v <= 0 for v in b):
        raise ValueError("every entry of b must be positive")

    den_K = d["gain_denominator"]
    eta = d["eta"]
    riccati_converged = True
    if d["K"] is not None:
        K = d["K"]
    else:
        Kf, riccati_converged = lqr_gain_float(A, B, Q, R)
        if not riccati_converged:
            print("warning: the Riccati iteration did not converge; the gain K is only a proposal "
                  "and the exact checks below decide whether it is used", file=sys.stderr)
        K = [[rnd(Fr(v), den_K) for v in row] for row in Kf]

    AK = add(A, mul(B, K))
    S = add(Q, mul(mul(tr(K), R), K))

    facQ, facR = ldl(Q), ldl(R)
    if facQ is None or facR is None:
        raise ValueError("Q and R must be positive semidefinite")

    # Optional vertex plants: the same K, P and level must work for each of them.
    vertices = d["vertices"]

    def decrease_matrix(Pm, AKm):
        return sub(sub(Pm, mul(mul(tr(AKm), Pm), AKm)), S)

    dens = [d["weight_denominator"]] if d["weight_denominator"] is not None else \
        [10 ** e for e in range(1, 13)]
    # Without vertices the margin is used as given. With vertices it is doubled until the
    # decrease condition holds at every vertex.
    etas = [eta * 2 ** k for k in range(10)] if vertices else [eta]
    P = M = facP = facM = None
    vertex_data = []
    found = False
    for eta_try in etas:
        try:
            P_exact = lyapunov_exact(AK, scale(1 + eta_try, S))
        except ValueError:      # the Lyapunov equation has no unique solution
            continue
        for den_P in dens:
            P = [[rnd(P_exact[i][j], den_P) for j in range(n)] for i in range(n)]
            M = decrease_matrix(P, AK)
            facP, facM = ldl(P), ldl(M)
            if facP is None or facM is None or not all(v > 0 for v in facP[1]):
                continue
            vertex_data = []
            for Av, Bv in vertices:
                Mv = decrease_matrix(P, add(Av, mul(Bv, K)))
                facMv = ldl(Mv)
                if facMv is None:
                    break
                vertex_data.append(dict(A=Av, B=Bv, M=Mv, fac=facMv))
            if len(vertex_data) == len(vertices):
                found = True
                break
        if found:
            eta = eta_try
            break
    if not found:
        hint = "" if riccati_converged else ("; the floating-point Riccati iteration did not "
                                              "converge, so give a gain K in the design file")
        raise ValueError("no rounding of P passed the exact check; the gain may not be "
                         "stabilizing for the plant or for a vertex" + hint)

    G = add(C, mul(E, K))
    W = tr(solve(P, tr(G)))                      # row j solves P w = G_j
    s = [dot(G[j], W[j]) for j in range(q)]
    levels = [b[j] ** 2 / s[j] if s[j] > 0 else None for j in range(q)]
    finite = [(lv, j) for j, lv in enumerate(levels) if lv is not None]
    if not finite:
        raise ValueError("no constraint bounds the terminal set")
    alpha, jstar = min(finite)
    assert all(alpha * s[j] <= b[j] ** 2 for j in range(q))

    mu = lower_bound(Q)
    facMu = ldl(sub(Q, scale(mu, eye(n)))) if mu > 0 else None

    return dict(name=d["name"], n=n, m=m, q=q, A=A, B=B, Q=Q, R=R, C=C, E=E, b=b, K=K, P=P,
                alpha=alpha, AK=AK, G=G, M=M, W=W, s=s, levels=levels, jstar=jstar,
                facP=facP, facQ=facQ, facR=facR, facM=facM, den_P=den_P, eta=eta,
                mu=mu, facMu=facMu, vertices=vertex_data)


def lower_bound(Q):
    """A rational mu > 0 with Q - mu I positive semidefinite, or 0 if none is found."""
    n = len(Q)
    mu = min(Q[i][i] for i in range(n))
    for _ in range(60):
        if mu <= 0:
            return Fr(0)
        if ldl(sub(Q, scale(mu, eye(n)))) is not None:
            return mu
        mu = mu / 2
    return Fr(0)


# ----------------------------------------------------------------------------------------------
# Lean output


def lq(x):
    x = Fr(x)
    if x.denominator == 1:
        return str(x.numerator) if x >= 0 else f"({x.numerator})"
    return f"({x.numerator}/{x.denominator})"


def lmat(A):
    return "!![" + "; ".join(", ".join(lq(v) for v in row) for row in A) + "]"


def lvec(v):
    return "![" + ", ".join(lq(x) for x in v) + "]"


LEAN_VERTEX = r'''
/-! Vertex plant {i}. -/

def A{i} : Matrix (Fin {n}) (Fin {n}) ℝ := {A}
def B{i} : Matrix (Fin {n}) (Fin {m}) ℝ := {B}
def LM{i} : Matrix (Fin {n}) (Fin {n}) ℝ := {LM}
def dM{i} : Fin {n} → ℝ := {dM}

theorem factor_M{i} : (design.withPlant A{i} B{i}).M = LM{i}ᵀ * diagonal dM{i} * LM{i} := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [design, LQ.withPlant, LQ.M, LQ.AK, A{i}, B{i}, LM{i}, dM{i}, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.diagonal_apply] <;>
    norm_num

theorem dM{i}_nonneg : ∀ i, 0 ≤ dM{i} i := by
  intro i
  fin_cases i <;> simp [dM{i}] <;> norm_num

theorem decrease{i} (x : Fin {n} → ℝ) : 0 ≤ quad (design.withPlant A{i} B{i}).M x :=
  quad_nonneg_of_factor LM{i} dM{i} dM{i}_nonneg factor_M{i} x
'''

LEAN_POLYTOPE = r'''
/-! The polytope of plants spanned by the {r} vertex plants. -/

def Av : Fin {r} → Matrix (Fin {n}) (Fin {n}) ℝ
{Aarms}

def Bv : Fin {r} → Matrix (Fin {n}) (Fin {m}) ℝ
{Barms}

/-- The decrease form is nonnegative for every vertex plant. -/
theorem decrease_vertices :
    ∀ (i : Fin {r}) (x : Fin {n} → ℝ), 0 ≤ quad (design.withPlant (Av i) (Bv i)).M x
{arms}

/-- The terminal conditions hold for every plant in the polytope: for all nonnegative weights
`c` with sum one, the design with the plant `(∑ c i • Av i, ∑ c i • Bv i)` satisfies them. -/
theorem terminalLaw_polytope (c : Fin {r} → ℝ) (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1) :
    (design.withPlant (∑ i, c i • Av i) (∑ i, c i • Bv i)).problem.TerminalLaw design.κ :=
  design.terminalLaw_of_vertices certificate Av Bv decrease_vertices c hc hsum
'''

LEAN_TEMPLATE = r'''import LeanMPC.LinearQuadratic{extra_import}
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# {name}: a linear-quadratic design with an exact terminal certificate

Generated by `scripts/certify.py` from `scripts/designs/{stem}.json`. Do not edit by hand.

The terminal set `{{x | xᵀ P x ≤ α}}` has the largest admissible level `α = {alpha}`.
Constraint {jstar} is tight at this level.
-/

-- The proof scripts below are the same for every design, hence some steps are not needed for
-- this one.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

open Matrix

noncomputable section

namespace LeanMPC.Examples.{name}

/-- The design. -/
def design : LQ {n} {m} {q} where
  A := {A}
  B := {B}
  Q := {Q}
  R := {R}
  C := {C}
  E := {E}
  b := {b}
  K := {K}
  P := {P}
  α := {alpha}

/-! Factors of the four quadratic forms, `M = Lᵀ diag(d) L`. -/

def LP : Matrix (Fin {n}) (Fin {n}) ℝ := {LP}
def dP : Fin {n} → ℝ := {dP}
def LQ' : Matrix (Fin {n}) (Fin {n}) ℝ := {LQ}
def dQ : Fin {n} → ℝ := {dQ}
def LR : Matrix (Fin {m}) (Fin {m}) ℝ := {LR}
def dR : Fin {m} → ℝ := {dR}
def LM : Matrix (Fin {n}) (Fin {n}) ℝ := {LM}
def dM : Fin {n} → ℝ := {dM}

/-- Multipliers: row `j` solves `P w = G j`. -/
def W : Matrix (Fin {q}) (Fin {n}) ℝ := {W}

theorem symm_P : design.Pᵀ = design.P := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem factor_P : design.P = LPᵀ * diagonal dP * LP := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [design, LP, dP, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply] <;>
    norm_num

theorem factor_Q : design.Q = LQ'ᵀ * diagonal dQ * LQ' := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [design, LQ', dQ, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply] <;>
    norm_num

theorem factor_R : design.R = LRᵀ * diagonal dR * LR := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [design, LR, dR, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply] <;>
    norm_num

theorem factor_M : design.M = LMᵀ * diagonal dM * LM := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [design, LQ.M, LQ.AK, LM, dM, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.diagonal_apply] <;>
    norm_num

theorem dP_nonneg : ∀ i, 0 ≤ dP i := by
  intro i
  fin_cases i <;> simp [dP] <;> norm_num

theorem dQ_nonneg : ∀ i, 0 ≤ dQ i := by
  intro i
  fin_cases i <;> simp [dQ] <;> norm_num

theorem dR_nonneg : ∀ i, 0 ≤ dR i := by
  intro i
  fin_cases i <;> simp [dR] <;> norm_num

theorem dM_nonneg : ∀ i, 0 ≤ dM i := by
  intro i
  fin_cases i <;> simp [dM] <;> norm_num

/-- The exact certificate of the terminal ingredients. -/
def certificate : design.Certificate where
  symm := symm_P
  posP := quad_nonneg_of_factor LP dP dP_nonneg factor_P
  posQ := quad_nonneg_of_factor LQ' dQ dQ_nonneg factor_Q
  posR := quad_nonneg_of_factor LR dR dR_nonneg factor_R
  posM := quad_nonneg_of_factor LM dM dM_nonneg factor_M
  W := W
  solve := by
    intro j
    funext i
    fin_cases j <;> fin_cases i <;>
      simp [design, LQ.G, W, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      norm_num
  bound := by
    intro j
    fin_cases j <;> simp [design] <;> norm_num
  level := by
    intro j
    fin_cases j <;>
      simp [design, LQ.G, W, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      norm_num

/-- The terminal conditions hold for the terminal control law `u = K x`. -/
theorem terminalLaw : design.problem.TerminalLaw design.κ := certificate.terminalLaw

/-- The level is the largest admissible one: for every larger level, the terminal set contains
a state at which the terminal control law violates constraint {jstar}. -/
theorem level_maximal {{α' : ℝ}} (hα' : design.α < α') :
    ∃ x : Fin {n} → ℝ, quad design.P x ≤ α' ∧ (x, design.κ x) ∉ design.problem.Z := by
  refine certificate.level_maximal {jstar} (by simp [design]) ?_
  have hs : design.G {jstar} ⬝ᵥ certificate.W {jstar} = {sstar} := by
    simp [certificate, design, LQ.G, W, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      norm_num
  have hb : design.b {jstar} = {bstar} := by simp [design]
  have hα : design.α = {alpha} := rfl
  rw [hs, hb]
  rw [hα] at hα'
  nlinarith

/-- The level of the design is the greatest level at which the terminal control law satisfies
the constraints on the terminal set. -/
theorem level_isGreatest :
    IsGreatest {{α' : ℝ | ∀ x : Fin {n} → ℝ, quad design.P x ≤ α' →
      (x, design.κ x) ∈ design.problem.Z}} design.α := by
  refine certificate.isGreatest_level {jstar} (by simp [design]) ?_
  have hs : design.G {jstar} ⬝ᵥ certificate.W {jstar} = {sstar} := by
    simp [certificate, design, LQ.G, W, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ] <;>
      norm_num
  have hb : design.b {jstar} = {bstar} := by simp [design]
  have hα : design.α = {alpha} := rfl
  rw [hs, hb, hα]
  norm_num

/-- Closed-loop guarantees for every run of the design: the constraints hold at all times and
the plan cost decreases by the stage cost, up to the tolerance of the solver. -/
theorem closed_loop {{ε : ℕ → ℝ}} {{x : ℕ → Fin {n} → ℝ}} {{a : ℕ → Fin {m} → ℝ}}
    {{r : ℕ → List (Fin {m} → ℝ)}} (hrun : design.problem.Run design.κ ε x a r)
    (h0 : design.problem.Admissible (x 0) (a 0 :: r 0)) :
    (∀ k, (x k, a k) ∈ design.problem.Z) ∧
      ∀ k, design.problem.cost (x (k + 1)) (a (k + 1) :: r (k + 1)) ≤
        design.problem.cost (x k) (a k :: r k) - design.problem.ℓ (x k) (a k) + ε k :=
  ⟨fun k => hrun.constraint terminalLaw h0 k, fun k => hrun.cost_step terminalLaw h0 k⟩
{convergence}{polytope}
end LeanMPC.Examples.{name}
'''

LEAN_CONVERGENCE = r'''
/-! Factor of `Q - μ I` with `μ = {mu}`. -/

def LS : Matrix (Fin {n}) (Fin {n}) ℝ := {LS}
def dS : Fin {n} → ℝ := {dS}

theorem factor_S :
    design.Q - ({mu} : ℝ) • (1 : Matrix (Fin {n}) (Fin {n}) ℝ) = LSᵀ * diagonal dS * LS := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [design, LS, dS, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal_apply,
      Matrix.one_apply] <;>
    norm_num

theorem dS_nonneg : ∀ i, 0 ≤ dS i := by
  intro i
  fin_cases i <;> simp [dS] <;> norm_num

/-- The state converges to the origin along every run of the design whose tolerances are
nonnegative and summable. -/
theorem tendsto_zero {{ε : ℕ → ℝ}} {{x : ℕ → Fin {n} → ℝ}} {{a : ℕ → Fin {m} → ℝ}}
    {{r : ℕ → List (Fin {m} → ℝ)}} (hrun : design.problem.Run design.κ ε x a r)
    (h0 : design.problem.Admissible (x 0) (a 0 :: r 0)) (hε0 : ∀ k, 0 ≤ ε k)
    (hε : Summable ε) : Filter.Tendsto x Filter.atTop (nhds 0) :=
  certificate.tendsto_zero (μ := {mu}) (by norm_num)
    (le_quad_of_factor LS dS dS_nonneg factor_S) hrun h0 hε0 hε
'''


def emit_lean(c, stem):
    LP, dP = c["facP"]
    LQm, dQ = c["facQ"]
    LR, dR = c["facR"]
    LM, dM = c["facM"]
    j = c["jstar"]
    convergence = ""
    if c["facMu"] is not None:
        LS, dS = c["facMu"]
        convergence = LEAN_CONVERGENCE.format(n=c["n"], m=c["m"], mu=lq(c["mu"]),
                                              LS=lmat(tr(LS)), dS=lvec(dS))
    polytope = ""
    verts = c["vertices"]
    if verts:
        r = len(verts)
        for i, v in enumerate(verts):
            LMv, dMv = v["fac"]
            polytope += LEAN_VERTEX.format(i=i, n=c["n"], m=c["m"], A=lmat(v["A"]),
                                           B=lmat(v["B"]), LM=lmat(tr(LMv)), dM=lvec(dMv))
        polytope += LEAN_POLYTOPE.format(
            r=r, n=c["n"], m=c["m"],
            Aarms="\n".join(f"  | {i} => A{i}" for i in range(r)),
            Barms="\n".join(f"  | {i} => B{i}" for i in range(r)),
            arms="\n".join(f"  | {i} => decrease{i}" for i in range(r)))
    return LEAN_TEMPLATE.format(
        convergence=convergence, polytope=polytope,
        extra_import="\nimport LeanMPC.Polytopic" if verts else "",
        name=c["name"], stem=stem, n=c["n"], m=c["m"], q=c["q"],
        A=lmat(c["A"]), B=lmat(c["B"]), Q=lmat(c["Q"]), R=lmat(c["R"]), C=lmat(c["C"]),
        E=lmat(c["E"]), b=lvec(c["b"]), K=lmat(c["K"]), P=lmat(c["P"]), alpha=lq(c["alpha"]),
        LP=lmat(tr(LP)), dP=lvec(dP), LQ=lmat(tr(LQm)), dQ=lvec(dQ), LR=lmat(tr(LR)),
        dR=lvec(dR), LM=lmat(tr(LM)), dM=lvec(dM), W=lmat(c["W"]), jstar=j,
        sstar=lq(c["s"][j]), bstar=lq(c["b"][j]))


def summary(c):
    def m2(A):
        return [[str(v) for v in row] for row in A]

    return dict(
        name=c["name"], n=c["n"], m=c["m"], q=c["q"], K=m2(c["K"]), P=m2(c["P"]),
        alpha=str(c["alpha"]), alpha_float=float(c["alpha"]), tight_constraint=c["jstar"],
        margin=str(c["eta"]), weight_denominator=c["den_P"], mu=str(c["mu"]),
        vertices=[dict(A=m2(v["A"]), B=m2(v["B"]), decrease_matrix=m2(v["M"]),
                       LM=m2(tr(v["fac"][0])), dM=[str(x) for x in v["fac"][1]])
                  for v in c["vertices"]],
        levels=[None if lv is None else str(lv) for lv in c["levels"]],
        levels_float=[None if lv is None else float(lv) for lv in c["levels"]],
        s=[str(v) for v in c["s"]], W=m2(c["W"]), G=m2(c["G"]), decrease_matrix=m2(c["M"]),
        LP=m2(tr(c["facP"][0])), dP=[str(v) for v in c["facP"][1]],
        LM=m2(tr(c["facM"][0])), dM=[str(v) for v in c["facM"][1]],
        tight_witness=[str(c["b"][c["jstar"]] / c["s"][c["jstar"]] * w) for w in c["W"][c["jstar"]]])


def main(argv):
    if len(argv) != 2:
        print(__doc__)
        return 2
    path = Path(argv[1])
    try:
        spec = json.loads(path.read_text(encoding="utf-8"))
        c = certify(spec)
    except (OSError, ValueError) as e:      # json.JSONDecodeError is a ValueError
        print(f"error: {path}: {e}", file=sys.stderr)
        return 1
    root = Path(__file__).resolve().parent.parent
    out_lean = root / "LeanMPC" / "Examples" / f"{c['name']}.lean"
    out_lean.parent.mkdir(parents=True, exist_ok=True)
    out_lean.write_text(emit_lean(c, path.stem), encoding="utf-8")
    out_json = path.with_suffix(".certificate.json")
    out_json.write_text(json.dumps(summary(c), indent=2), encoding="utf-8")
    print(f"design      {c['name']}  (n={c['n']}, m={c['m']}, q={c['q']})")
    print(f"K         = {[[str(v) for v in row] for row in c['K']]}")
    print(f"P         = {[[str(v) for v in row] for row in c['P']]}")
    print(f"alpha     = {c['alpha']} = {float(c['alpha']):.6f}, tight constraint {c['jstar']}")
    print(f"levels    = {[None if lv is None else round(float(lv), 4) for lv in c['levels']]}")
    print(f"wrote       {out_lean}")
    print(f"wrote       {out_json}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
