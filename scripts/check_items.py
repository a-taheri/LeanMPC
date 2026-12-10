"""Item check (M9): every item of the specification has its row in docs/THEOREM_MAP.md.

The lists below are the full list of rows that map the items of spec revision 7:
- ENDPOINT_ROWS: the first cell of every row of the endpoint tables (section "Endpoints"), one row
  per item, sub-item or separate claim of Lemma 0, Lemma 1.1, Theorems 1-6, the claims of D0.2, D3,
  D4 and D5.3 that are endpoints, the not-Lean-target row of 5.4, and the 13 controls;
- COVERAGE_ROWS: the first two cells of every row of the three tables of the section "Coverage of
  the specification" (claims inside definitions, parts that are not Lean targets, explanatory
  sentences).
The check fails if a listed row is missing (removing any row fails) or if a table has a row that
is not listed. Run from the project root: python scripts/check_items.py
"""
import io
import re
import sys
from collections import Counter

ENDPOINT_ROWS = [
    # D0 and Lemma 0
    'D0.2 explicit form (admissibility)',
    'D0.2 explicit form (cost)',
    'Lemma 0(a), admissibility',
    'Lemma 0(a), cost',
    'Lemma 0(b)',
    'Lemma 0(c), monotonicity',
    'Lemma 0(c), characterisation',
    # Lemma 1.1 and Theorem 1
    'Lemma 1.1(1)',
    'Lemma 1.1(2)',
    'Lemma 1.1(3)',
    'Lemma 1.1(4), `(N−1,N) ∈ 𝒯 ⇔ S_N`',
    'Lemma 1.1(4), `(0,N) ∈ 𝒯 ⇔ WTC_N`',
    'Lemma 1.1(4), `(N,N) ∈ 𝒯 ⇔ ∀x, V_{N+1}(x) ≤ V_N(x)`',
    'Lemma 1.1(5), first part',
    'Lemma 1.1(5), converse',
    'Lemma 1.1(5), finite nonempty `U`',
    '1.1(i), `β(P)` admissible',
    '1.1(i), `𝒯(P) = U_{β(P)}`',
    '1.1(ii)',
    '1.1(iii)',
    '1.4(i), `N_S ≤ N_T`',
    '1.4(i), `N_S = 1 ⇔ N_T = 1`',
    '1.4(ii), `S_N ⇔ N_S ≤ N`',
    '1.4(ii), `WTC_N ⇔ N_T ≤ N`',
    '1.4(iii)',
    '1.4(iv)',
    '1.5(i), `𝒯(E1)`',
    '1.5(i), onsets',
    '1.5(ii)',
    '1.5(iii)',
    '1.5(iv)',
    '1.2',
    '1.3',
    '1.4(iii)',
    # Theorem 2
    '2.1',
    '2.2, descent and sum bound',
    '2.2, summability and convergence',
    '2.3',
    '2.3, remark (`ℓ ≥ 0`, `V_f ≥ 0`; `U` finite)',
    '2.4',
    '2.5, `W_b ⊆ W_{b′}`, `B_{b′} ≤ B_b`',
    '2.5, `Λ(N−b,b) ⇒ Λ(N−b′,b′)`',
    '2.6',
    # Theorem 3 and D3
    '3.1',
    '3.2',
    '3.2, "in particular when U is finite"',
    '3.3',
    '3.4',
    '3.5',
    'D3 remark (amended, A-2)',
    '3.6(a), `R = (−∞,0]` and `S ∩ R = {0}`',
    '3.6(a), `X_N = [−√q_N, √q_N]`',
    '3.6(a), `(q_N)` strictly increasing',
    '3.6(a), `q_N → q_∞`, the unique positive solution of `q = 1/4 + q^{1/4}`',
    '3.6(a), `⋃_{N≥1} X_N = (−√q_∞, √q_∞)`',
    '3.6(b), `CL(ℝ)` with `κ_f ≡ 0`, `W* = C* = ℝ`',
    '3.6(b), `P[ℝ]`: `X_N = ℝ`, `V_N ≡ 0`, the zero plan is the unique optimal plan',
    '3.6(c)',
    # Theorem 4 and D4
    'D4, "every policy has `J > −∞`"',
    '4.0 (robust Bellman)',
    '4.1',
    '4.2, `P_N ⇒ Σ_N`',
    '4.2, deterministic case: `Σ_N ⇔ P_N`',
    '4.2, deterministic case: `RS_N ⇔ S_N(P_g)`',
    '4.2, "in general `Σ_N` does not imply `P_N`"',
    '4.3, `Σ_N ⇒ (∀x, V^r_{N+1} ≤ V^r_N) ⇒ Σ_{N+1}`',
    '4.3, `RS_N ⇒ RS_{N+1}`',
    '4.4(i)',
    '4.4(ii)',
    '4.4(iii)',
    '4.5',
    # Theorem 5 and D5
    '5.1, `RSF_N ⇒ RSF_{N+1}`',
    '5.1, `(∃ N ≥ 1, RSF_N) ⇔ (X_N)` eventually constant',
    '5.1, "in that case `N^r_S ≤ 2^n`"',
    '5.2, `X_N = enc(min(N, 2^k − 1))`',
    '5.2, `N^r_S(C_k) = 2^k`; `n = 2k`, `N^r_S = 2^{n/2}`',
    '5.3',
    '5.4a',
    'D5.3, presentations',
    '5.4b, `CPre(enc b) = enc(G b)`',
    '5.4b, `X_N = enc(G^N(b₀))`',
    '5.4b, `(∃ N ≥ 1, RSF_N) ⇔` orbit eventually constant',
    '5.4c, `Y_{N+1} = Pre_R(Y_N)`',
    '5.4c, `Pre_R` preserves arbitrary unions',
    '5.4c, `RSF_N ⇔ Y_{N−1} ⊆ Y_N`',
    '5.5(a)',
    '5.5(b)',
    '5.4, complexity classification (PSPACE-completeness; polynomial time for nominal systems), and 5.5(c)',
    # Theorem 6
    '6.0(a)',
    '6.0(b)',
    '6.0(c), `Λ_δ(α,β) ⇒ Λ_δ(α+γ, β−γ)` for `0 ≤ γ ≤ β`',
    '6.0(c), `Λ_δ(α,β) ⇒ Λ_δ(α,β′)` for `β′ ≥ β`',
    '6.1',
    '6.2',
    '6.3',
    '6.5',
    '6.4(a)',
    '6.4(b), with "in particular"',
    '6.4(c)',
    # Controls
    'Control C3.1',
    'Control C4.1',
    'Control C4.2',
    'Control C1.1',
    'Control C1.2',
    'Control C1.3',
    'Control C1.4',
    'Control C2.1',
    'Control C3.2',
    'Control C5.1',
    'Control C5.2',
    'Control C5.3',
    'Control C6.1',
]

COVERAGE_ROWS = [
    ('D0.2', 'explicit form of `A_N` and `J_N` ("to be proved")'),
    ('D0.7', '"Strong feasibility at N is S_N of the feasibility-only version"'),
    ('D0.7', '"Its plans are walks" (digraph problems)'),
    ('D0.8', '"i.e. (u_1,…,u_{N−1}, κ_f(φ_N(x,u)))"'),
    ('D1.2', '"The subtraction is truncated in ℕ∞, so 0 − 1 = 0"'),
    ('D1.2', '"ρ_a = −1 exactly when β_a = 0"'),
    ('Lemma 1.1(5)', '"`Nonempty (X → U)`, i.e. U ≠ ∅ or X = ∅"'),
    ('D3', '`CL(S)` ⇔ some `κ_f` satisfies (4)–(6) on `S` for `P[S]` (with `Nonempty (X → U)`)'),
    ('D4', '"Every policy has J > −∞"'),
    ('D4', '"the first input of π = node u σ is u"'),
    ('D5.3', '"Every G has a DNF presentation: the minterms of G form one"'),
    ('3.6', 'the LeanMPC paper writes Example 1 with `U = [0,1/4]` and `Z = X × U`'),
    ('D5.1', 'Theorem 5 is Theorem 4 with `ℓ ≡ 0`, `V_f ≡ 0`, finite `X` and finite disturbance sets'),
    ('5.4', 'complexity classification (PSPACE-completeness; polynomial time for nominal systems)'),
    ('5.5(c)', '`N^r_S ≤ (n−1)² + 2` for nominal systems with `N^r_S < ∞` (hypothesis added in revision 7, amendment A-3)'),
    ('D6.4', 'the flow as the solution of `ż = 2πi(1 + u(t)) z`'),
    ('D0.6', '"WTC_1 is the weak terminal condition of the LeanMPC paper"'),
    ('D2', 'the *Interpretation* paragraph (computation delay, ε-optimal solver)'),
    ('D6.1', '"which avoids dependent types indexed by durations"'),
    ('D6.4', '"identified with the plane ℝ²"'),
    ('D6.4', '"(a closed sector)"'),
    ('§10', '"Reference values for 3.6(a): q_2 ≈ 0.9571067811, q_3 ≈ 1.2390997641, q_∞ ≈ 1.322350151"'),
]


def cells(line):
    """The cells of a Markdown table row (an escaped pipe stays inside its cell)."""
    marker = "<<PIPE>>"
    parts = line.strip().replace("\\|", marker).strip("|").split("|")
    return [c.strip().replace(marker, "\\|") for c in parts]


def table_rows(text):
    return [cells(line) for line in text.splitlines()
            if line.strip().startswith("|") and not re.match(r"^\|[-| ]+\|$", line.strip())]


text = io.open("docs/THEOREM_MAP.md", encoding="utf-8").read()
endpoints = text[text.index("## Endpoints (spec §11)"):text.index("## Definitions")]
coverage = text[text.index("## Coverage of the specification (M9)"):text.index("## Reviewer record")]
found_end = Counter(r[0] for r in table_rows(endpoints) if r[0] != "Item")
found_cov = Counter((r[0], r[1]) for r in table_rows(coverage) if r[0] != "Spec")
problems = []
for label in (Counter(ENDPOINT_ROWS) - found_end):
    problems.append("missing endpoint row: " + label)
for label in (found_end - Counter(ENDPOINT_ROWS)):
    problems.append("unexpected endpoint row: " + label)
for key in (Counter(COVERAGE_ROWS) - found_cov):
    problems.append("missing coverage row: " + key[0] + " | " + key[1])
for key in (found_cov - Counter(COVERAGE_ROWS)):
    problems.append("unexpected coverage row: " + key[0] + " | " + key[1])
if problems:
    print("item check FAILED:")
    print("\n".join(problems))
    sys.exit(1)
print(f"item check passed: all {len(ENDPOINT_ROWS)} rows of the endpoint tables and all "
      f"{len(COVERAGE_ROWS)} rows of the coverage tables of THEOREM_MAP are present, and no "
      "other row")
