# Six theorems on model predictive control — formalization specification (Lean 4 / Mathlib)

Version 2026-12-10, revision 7.
- Revision 2: Lemma 1.1(5) (converse) and the remark in D3 assume that some map X → U exists (`Nonempty (X → U)`).
- Revision 3: Lemma 1.1(5) states the case of a finite nonempty U as a separate sentence. Theorem 4.4 states the hypotheses of (i), (ii) and (iii) separately, and (ii) assumes J(π_0) < ⊤. §13 assigns every control to a milestone and places Theorem 1.3 in M5, together with Theorem 1.2.
- Revision 4: §10 no longer prescribes `decide` for the controls. §11 lists the remark in D3 and the bound J > −∞ of D4 as endpoints. The Reviewer writes its findings to a separate review file (§2, §12, §13).
- Revision 5: Theorem 1.4(iii) is placed in Ladder/Realisation (§2, §11, §13). Theorems 6.2, 6.3 and 6.5 state the condition 0 < δ ≤ T explicitly. The minterm claim of D5.3 is an endpoint; the remarks in 3.6 and D5.1 are marked as not Lean targets.
- Revision 6: in D6.4 the description of the flow as the solution of an ODE is marked as a remark; the flow is defined by its explicit formula. C6.1 is stated for both costs. §12.4 accepts an endpoint that is strictly stronger than its item when the item follows from it in one step.
- Revision 7: the cited bound 5.5(c) states its hypothesis N^r_S < ∞. Nothing changes for the Lean targets.

This document is the working specification for a Lean 4 formalization of six theorems on model predictive control (MPC). It fixes:
- the definitions;
- the exact statements;
- the explicit constructions used as witnesses;
- the control examples;
- the module layout;
- the acceptance criteria.

The implementing agent works from this document. It contains no proofs: all proofs are to be developed in Lean from the definitions and statements given here. The companion document *MPC_Six_Theorems_Statements.md* lists the same statements with the same numbering.

All results are stated in the abstract setting of the LeanMPC paper (Section 2): a problem P = (X, U, f, Z, ℓ, V_f, X_f) over arbitrary state and input sets, without topology, compactness or sign assumptions. Theorems 4 and 5 add disturbances. Theorem 6 replaces discrete steps by signals of real duration.

| # | Theorem | Area | Items |
|---|---|---|---|
| T1 | Completeness of the horizon conditions | MPC without terminal ingredients | Lemma 1.1, 1.1–1.5 |
| T2 | Exact condition for MPC with committed inputs | suboptimal and real-time MPC | 2.1–2.6 |
| T3 | Only reached terminal states matter | terminal ingredients, nonlinear MPC | 3.1–3.6 |
| T4 | Exact condition for robust min-max MPC | robust MPC | 4.0–4.5 |
| T5 | Exponential horizons and the complexity of robust recursive feasibility | robust MPC, verification | 5.1–5.5 |
| T6 | Sampled-data MPC: exact condition and sampling paradox | continuous-time MPC | 6.0–6.5 |

---

## 1. Conventions and Lean design decisions

| # | Convention | Lean representation |
|---|---|---|
| C1 | ℕ = {0,1,2,…}. Horizons N ∈ ℕ. Shift-type properties are stated for N ≥ 1. | `ℕ`; write N ≥ 1 as `M + 1` where convenient |
| C2 | Optimal values lie in [−∞,+∞]; an infimum over the empty set is +∞. | `EReal` with `⨅` |
| C3 | The cost of an admissible plan is a real number. | `ℝ`, coerced to `EReal` when compared with values |
| C4 | Onsets and thresholds lie in ℕ ∪ {∞}; a minimum over the empty set is ∞. | `ℕ∞`, defined with `⨅` |
| C5 | Tolerances δ, ε, η are strictly positive reals and enter as "≤ … + δ". | explicit hypotheses `0 < δ` |
| C6 | A plan of length N is an N-tuple of inputs; input 0 is applied first. | `Fin N → U`; recursion via `Fin.cons`, `Fin.tail`, `Fin.snoc`, `Fin.append` |
| C7 | Durations in continuous time are non-negative reals. | `ℝ≥0` (`open NNReal`) |
| C8 | Sets; finite systems. | `Set α`; finite systems use `Fintype`, `DecidableEq`, `Finset` |
| C9 | Classical reasoning is used freely. | `open Classical` permitted |
| C10 | Trusted base: the Lean kernel and Mathlib. | permitted axioms: `propext`, `Classical.choice`, `Quot.sound` |

A definition may be implemented in a different but equivalent form, for example plans as lists. The equivalence with the form given here must then be proved as a lemma and recorded in `docs/THEOREM_MAP.md`. The code blocks below are suggested signatures.

---

## 2. Project layout

```
LeanMPCTheorems/
├── README.md                     build and audit commands, summary of the endpoint map
├── lean-toolchain                pinned Lean 4 release
├── lakefile.toml                 Mathlib pinned to the matching release; autoImplicit disabled
├── lake-manifest.json
├── LeanMPCTheorems.lean          imports every module below
├── LeanMPCTheorems/
│   ├── Basic/Problem.lean        D0.1–D0.3: problems, plans, costs, values, reach sets
│   ├── Basic/Lemma0.lean         Lemma 0: splitting, Bellman, reach
│   ├── Basic/Properties.lean     D0.4–D0.8: terminal laws, S_N, WTC_N, special classes, closed loop
│   ├── Ladder/Rungs.lean         D1.1–D1.3, Lemma 1.1
│   ├── Ladder/Profiles.lean      Theorem 1.1
│   ├── Ladder/Realisation.lean   Theorems 1.2, 1.3 and 1.4(iii)
│   ├── Ladder/Onsets.lean        Theorems 1.4 (except (iii)) and 1.5
│   ├── Committed.lean            Theorem 2
│   ├── Terminal/Reached.lean     Theorems 3.1–3.5
│   ├── Terminal/Example1.lean    Theorem 3.6
│   ├── Robust/Policies.lean      D4, Lemma 4.0
│   ├── Robust/MinMax.lean        Theorems 4.1–4.5
│   ├── Robust/Finite.lean        D5.1, Theorems 5.1, 5.3, 5.4a
│   ├── Robust/Counter.lean       D5.2, Theorem 5.2
│   ├── Robust/DualRail.lean      D5.3, Theorem 5.4b
│   ├── Robust/Nominal.lean       Theorems 5.4c, 5.5(a), 5.5(b)
│   ├── Sampled/System.lean       D6.1–D6.3, Lemma 6.0
│   ├── Sampled/Shift.lean        Theorems 6.1–6.3, 6.5
│   ├── Sampled/Rotation.lean     D6.4, Theorem 6.4
│   └── Controls.lean             control examples (§10)
├── scripts/Audit.lean            axiom audit of every endpoint (§12)
└── docs/
    ├── THEOREM_MAP.md            item ↔ Lean declaration ↔ file ↔ line
    ├── REVIEW_*.md               independent milestone reviews (§13)
    └── VALIDATION.md             toolchain, Mathlib revision, commands, results
```

---

## 3. Common setting (D0) and Lemma 0

**D0.1 (problem).**
```lean
structure Problem (X U : Type*) where
  f  : X → U → X          -- dynamics
  Z  : Set (X × U)        -- state–input constraint set
  ℓ  : X → U → ℝ          -- stage cost
  Vf : X → ℝ              -- terminal cost
  Xf : Set X              -- terminal set
```

**D0.2 (plans, admissibility, cost, value).** Fix N ∈ ℕ, x ∈ X and u : Fin N → U. Write u₀ = u 0 and tail u = Fin.tail u. The following are defined by recursion on N:
- *final state:* φ_0(x,u) = x and φ_{N+1}(x,u) = φ_N(f(x,u₀), tail u);
- *admissibility:* Adm_0(x,u) :⇔ x ∈ X_f, and Adm_{N+1}(x,u) :⇔ (x,u₀) ∈ Z ∧ Adm_N(f(x,u₀), tail u);
- *cost:* J_0(x,u) = V_f(x) and J_{N+1}(x,u) = ℓ(x,u₀) + J_N(f(x,u₀), tail u);
- *sets and value:* A_N(x) = { u : Adm_N(x,u) }, V_N(x) = ⨅_{u ∈ A_N(x)} J_N(x,u) ∈ EReal, and X_N = { x : A_N(x) ≠ ∅ }.

*Prefix states* are s_0 = x and s_{i+1} = f(s_i, u_i) for i < N. Equivalent explicit form, to be proved:
- u ∈ A_N(x) ⇔ (∀ i < N, (s_i,u_i) ∈ Z) ∧ s_N ∈ X_f;
- J_N(x,u) = V_f(s_N) + Σ_{i<N} ℓ(s_i,u_i).

**D0.3 (reach sets).** R_0 = X; R_{b+1} = { f(x,u) : x ∈ R_b, (x,u) ∈ Z }; R = R_1.

**D0.4 (terminal law).** A map κ_f : X → U satisfies (4)–(6) on S ⊆ X if every x ∈ S satisfies:
- (4) (x,κ_f(x)) ∈ Z;
- (5) f(x,κ_f(x)) ∈ X_f;
- (6) ℓ(x,κ_f(x)) + V_f(f(x,κ_f(x))) ≤ V_f(x).

**D0.5 (shift property, N ≥ 1).** S_N :⇔ ∀x ∀u ∈ A_N(x) ∀δ > 0 ∃v ∈ A_N(f(x,u₀)): J_N(f(x,u₀),v) ≤ J_N(x,u) − ℓ(x,u₀) + δ.

**D0.6 (horizon-N weak terminal condition, N ∈ ℕ).** WTC_N :⇔ ∀y ∈ X_f ∩ R_N ∀δ > 0 ∃v: (y,v) ∈ Z ∧ f(y,v) ∈ X_f ∧ ℓ(y,v) + V_f(f(y,v)) ≤ V_f(y) + δ. WTC_1 is the weak terminal condition of the LeanMPC paper.

**D0.7 (special classes).**
- *Feasibility-only problem:* ℓ ≡ 0 and V_f ≡ 0. *Strong feasibility at N* is S_N of the feasibility-only version.
- *Digraph problem* P(V,E,T), for a finite type V, a relation E on V and T ⊆ V: X = U = V, f(x,u) = u, Z = { (x,u) : E x u }, ℓ ≡ 0, V_f ≡ 0, X_f = T. Its plans are walks.

**D0.8 (closed-loop sequence; Definition 1 of the LeanMPC paper).** Let N ≥ 1 and κ_f : X → U.
- The *shifted plan* of u at x is u⁺ = Fin.snoc (tail u) (κ_f(φ_N(x,u))), i.e. (u_1,…,u_{N−1}, κ_f(φ_N(x,u))).
- Sequences x : ℕ → X and u : ℕ → (Fin N → U) form a *closed-loop sequence* if, for every k:
  - x_{k+1} = f(x_k, u_k 0), and
  - if u_k⁺ (the shift of u_k at x_k) lies in A_N(x_{k+1}), then u_{k+1} ∈ A_N(x_{k+1}) and J_N(x_{k+1},u_{k+1}) ≤ J_N(x_{k+1},u_k⁺).

**Lemma 0.**
- (a) *Splitting.* For p : Fin k → U and q : Fin m → U:
  - Adm_{k+m}(x, Fin.append p q) ⇔ Pre_k(x,p) ∧ Adm_m(φ_k(x,p), q);
  - in that case J_{k+m}(x, Fin.append p q) = C_k(x,p) + J_m(φ_k(x,p), q).

  Here Pre_k(x,p) :⇔ ∀ i < k, (s_i,p_i) ∈ Z, and C_k(x,p) = Σ_{i<k} ℓ(s_i,p_i).
- (b) *Bellman.* V_{N+1}(x) = ⨅_{u : (x,u) ∈ Z} ( ℓ(x,u) + V_N(f(x,u)) ) in EReal.
- (c) *Reach.* R_{b+1} ⊆ R_b, and s ∈ R_b ⇔ ∃x ∃p : Fin b → U, Pre_b(x,p) ∧ φ_b(x,p) = s.

---

## 4. Theorem 1 — completeness of the horizon conditions

**D1.1 (rungs).**
- Λ(a,b) :⇔ ∀s ∈ R_b, V_{a+1}(s) ≤ V_a(s), for a, b ∈ ℕ.
- Ω = { (a,N) ∈ ℕ × ℕ : a ≤ N }, with the componentwise order.
- 𝒯(P) = { (a,N) ∈ Ω : Λ(a, N − a) } is the true-rung set.
- U ⊆ Ω is an *up-set* if p ∈ U, q ∈ Ω and p ≤ q imply q ∈ U. The principal up-set is ↑p = { q ∈ Ω : p ≤ q }.

**D1.2 (profiles).**
- β_a(P) = min { b ∈ ℕ : Λ(a,b) } ∈ ℕ∞.
- β : ℕ → ℕ∞ is *admissible* if ∀a: β_a ≠ ∞ ⇒ β_{a+1} ≤ β_a − 1. The subtraction is truncated in ℕ∞, so 0 − 1 = 0.
- U_β = { (a,N) ∈ Ω : β_a ≤ N − a }. For U ⊆ Ω, β^U_a = min { N − a : (a,N) ∈ U } ∈ ℕ∞.
- Equivalent notation: ρ_a = β_a − 1 ∈ {−1,0,1,…} ∪ {∞}, with ρ_a = −1 exactly when β_a = 0.

**D1.3 (onsets).** N_S = min { N ≥ 1 : S_N } and N_T = min { N ≥ 1 : WTC_N }, in ℕ∞.

**Lemma 1.1.**
- (1) Λ(a,b) ⇒ Λ(a,b+1).
- (2) Λ(a,b+1) ⇒ Λ(a+1,b).
- (3) 𝒯(P) is an up-set.
- (4) For N ≥ 1, (N−1,N) ∈ 𝒯 ⇔ S_N. For N ∈ ℕ:
  - (0,N) ∈ 𝒯 ⇔ WTC_N;
  - (N,N) ∈ 𝒯 ⇔ ∀x, V_{N+1}(x) ≤ V_N(x).
- (5) If some κ_f satisfies (4)–(6) on X_f ∩ R_N, then WTC_N holds. Conversely, suppose WTC_N holds, some map X → U exists (`Nonempty (X → U)`, i.e. U ≠ ∅ or X = ∅), and, for every y ∈ X_f ∩ R_N, the infimum of { ℓ(y,v) + V_f(f(y,v)) : (y,v) ∈ Z, f(y,v) ∈ X_f } is attained. Then some κ_f satisfies (4)–(6) on X_f ∩ R_N. In particular, if U is finite and nonempty, then WTC_N implies that some κ_f satisfies (4)–(6) on X_f ∩ R_N.

**Theorem 1.1 (shape).**
- (i) β(P) is admissible and 𝒯(P) = U_{β(P)}.
- (ii) For every up-set U, β^U is admissible and U_{β^U} = U.
- (iii) For every admissible β, U_β is an up-set and β^{U_β} = β.

**Theorem 1.2 (realisation).** For every up-set U ⊆ Ω there is a finite digraph problem P with 𝒯(P) = U.

**Theorem 1.3 (no further implications).** For p, q ∈ Ω the following are equivalent:
- (i) p ≤ q;
- (ii) for every problem P (over types in `Type`), p ∈ 𝒯(P) ⇒ q ∈ 𝒯(P);
- (iii) for every finite digraph problem P, p ∈ 𝒯(P) ⇒ q ∈ 𝒯(P).

**Theorem 1.4 (onsets).**
- (i) N_S ≤ N_T, and N_S = 1 ⇔ N_T = 1.
- (ii) For N ≥ 1: S_N ⇔ N_S ≤ N, and WTC_N ⇔ N_T ≤ N.
- (iii) Let p, q ∈ ℕ∞ with 1 ≤ p ≤ q and (p = 1 ⇒ q = 1). Then some finite digraph problem has N_S = p and N_T = q.
- (iv) For finite digraph problems and N ∈ ℕ: WTC_N ⇔ some κ_f satisfies (4)–(6) on X_f ∩ R_N.

**Theorem 1.5 (two states suffice; one does not).** Let E1 = P({c,z}, E, {z}) with E = {(c,c), (c,z), (z,c)}.
- (i) 𝒯(E1) = { (a,N) ∈ Ω : a ≥ 1 }, N_S(E1) = 2 and N_T(E1) = ∞.
- (ii) For every N ≥ 1, z ∈ X_f ∩ R_N, and no κ_f satisfies (4) and (5) at z.
- (iii) X_1 = {c}; the one-step plan (z) lies in A_1(c); z ∉ X_1; and X_N = {c,z} for every N ≥ 2.
- (iv) Every problem whose state type has exactly one element has N_S ∈ {1, ∞}.

---

## 5. Theorem 2 — MPC with committed inputs

**D2.** Let a ∈ ℕ, b ≥ 1 and N = a + b. In Lean the horizon may be written b + a to avoid casts between `Fin (a + b)` and `Fin (b + a)`.
- Rep_b(N) :⇔ ∀x ∀u ∈ A_N(x) ∀δ > 0 ∃v ∈ A_N(f(x,u_0)) such that:
  - (∀i, i + 1 < b ⇒ v_i = u_{i+1}), and
  - J_N(f(x,u_0),v) ≤ J_N(x,u) − ℓ(x,u_0) + δ.
- *Warm class:* W_b(x,p) = { q ∈ A_N(f(x,p_0)) : ∀i, i + 1 < b ⇒ q_i = p_{i+1} }, and B_b(x,p) = ⨅_{q ∈ W_b(x,p)} J_N(f(x,p_0),q) ∈ EReal.
- *b-warm ε-sequence,* for ε : ℕ → ℝ with every ε_k > 0: sequences x : ℕ → X and p : ℕ → (Fin N → U) such that:
  - p_0 ∈ A_N(x_0);
  - for every k: x_{k+1} = f(x_k, p_k 0), p_{k+1} ∈ W_b(x_k,p_k), and J_N(x_{k+1},p_{k+1}) ≤ B_b(x_k,p_k) + ε_k.

*Interpretation.* The b − 1 inputs that follow the applied one are kept from the previous plan, for example because of computation delay. The remaining a + 1 inputs are re-optimised by an arbitrary ε-optimal solver.

**Theorem 2.**
- **2.1** Λ(a,b) ⇔ Rep_b(N).
- **2.2** Assume Λ(a,b). Every b-warm ε-sequence satisfies, for all k and K:
  - p_k ∈ A_N(x_k);
  - J_N(x_{k+1},p_{k+1}) ≤ J_N(x_k,p_k) − ℓ(x_k,p_k 0) + ε_k;
  - Σ_{k<K} ℓ(x_k,p_k 0) ≤ J_N(x_0,p_0) − J_N(x_K,p_K) + Σ_{k<K} ε_k.

  If moreover ℓ ≥ 0, V_f ≥ 0 and ε is summable, then:
  - k ↦ ℓ(x_k,p_k 0) is summable and tends to 0;
  - σ(x_k) → 0 for every σ : X → ℝ with σ ≥ 0 and σ(x) ≤ ℓ(x,u) for all (x,u) ∈ Z.
- **2.3** Assume Λ(a,b) and V_{a+1}(s) > −∞ for every s ∈ R_b. Then for every x_0, every p_0 ∈ A_N(x_0) and every ε with all ε_k > 0, there is a b-warm ε-sequence starting at (x_0,p_0). The hypothesis on V_{a+1} holds whenever ℓ ≥ 0 and V_f ≥ 0, and whenever U is finite.
- **2.4** If ¬Λ(a,b), there are x, p ∈ A_N(x) and η > 0 such that either W_b(x,p) = ∅, or every q ∈ W_b(x,p) satisfies J_N(f(x,p_0),q) ≥ J_N(x,p) − ℓ(x,p_0) + η.
- **2.5** For 1 ≤ b′ ≤ b ≤ N:
  - W_b(x,p) ⊆ W_{b′}(x,p) and B_{b′}(x,p) ≤ B_b(x,p);
  - Λ(N−b,b) ⇒ Λ(N−b′,b′).
- **2.6** Rep_1(N) ⇔ S_N, and Rep_N(N) ⇔ WTC_N.

---

## 6. Theorem 3 — only reached terminal states matter

**D3.** Fix X, U, f, Z, ℓ and V_f. P[S] denotes the problem with terminal set S ⊆ X.
- Γ_S(y) = { ℓ(y,v) + V_f(f(y,v)) : (y,v) ∈ Z, f(y,v) ∈ S } ⊆ ℝ. Its infimum inf Γ_S(y) is taken in EReal, and it is *attained* if it belongs to Γ_S(y).
- WTC(S) :⇔ ∀y ∈ S ∩ R, inf Γ_S(y) ≤ V_f(y).
- CL(S) :⇔ ∀y ∈ S ∃v: (y,v) ∈ Z ∧ f(y,v) ∈ S ∧ ℓ(y,v) + V_f(f(y,v)) ≤ V_f(y). If some map X → U exists (`Nonempty (X → U)`), this is equivalent to: some κ_f satisfies (4)–(6) on S for P[S].
- 𝒲 = { S : WTC(S) }, 𝒞 = { S : CL(S) }, W* = ⋃𝒲 and C* = ⋃𝒞.

**Theorem 3.**
- **3.1** For every S ⊆ X, every N ≥ 1 and every x, P[S] and P[S ∩ R_N] have the same admissible plans at x, the same costs and the same value V_N(x). The same holds for P[S] and P[S ∩ R].
- **3.2** CL(S) ⇒ WTC(S), and WTC(S) ⇔ WTC(S ∩ R). Suppose that inf Γ_S(y) is attained for every y ∈ S ∩ R with Γ_S(y) ≠ ∅; this holds in particular when U is finite. Then WTC(S) ⇔ CL(S ∩ R).
- **3.3** 𝒲 and 𝒞 are closed under arbitrary unions; W* ∈ 𝒲, C* ∈ 𝒞 and C* ⊆ W*. For every S ∈ 𝒲 and N ≥ 1, X_N(P[S]) ⊆ X_N(P[W*]) and V_N(P[S]) ≥ V_N(P[W*]). The same holds for 𝒞 and C*.
- **3.4** Suppose inf Γ_{W*}(y) is attained for every y ∈ W* ∩ R. Then W* ∩ R = C* ∩ R, and for every N ≥ 1, P[W*] and P[C*] have the same admissible plans, costs and values.
- **3.5** *(Gap without attainment.)* Take a one-point state type X = {0}, U = ℝ, f ≡ 0, Z = { (0,u) : u > 0 }, ℓ(0,u) = u and V_f ≡ 0. Then:
  - W* = {0} and C* = ∅;
  - for every N ≥ 1, X_N(P[W*]) = {0} and X_N(P[C*]) = ∅.
- **3.6** *(Example 1 of the LeanMPC paper.)* X = ℝ, U = ℝ, Z = { (x,u) : 0 ≤ u ≤ 1/4 }, f(x,u) = −(x² − u)², ℓ(x,u) = u² and V_f ≡ 0. (Remark, not a Lean target: the LeanMPC paper writes the same system with U = [0,1/4] and Z = X × U.) Let q_1 = 1/4 and q_{N+1} = 1/4 + q_N^{1/4}, where q^{1/4} = √√q.
  - (a) R = (−∞,0], so for S = [0,1], S ∩ R = {0}. For P[[0,1]] and every N ≥ 1, X_N = [−√q_N, √q_N]. The sequence (q_N) is strictly increasing and converges to the unique positive solution q_∞ of q = 1/4 + q^{1/4}. Moreover ⋃_{N≥1} X_N = (−√q_∞, √q_∞).
  - (b) CL(ℝ) holds with κ_f ≡ 0, and W* = C* = ℝ. For P[ℝ] and every N ≥ 1: X_N = ℝ, V_N ≡ 0, and for every x the zero plan is the unique u ∈ A_N(x) with J_N(x,u) = V_N(x).
  - (c) Consider P[[0,1]], κ_f ≡ 0 and N ≥ 4, and let p_N = (0, …, 0, 1/4, 1/4, (17/256)⁴), with N − 3 leading zeros. Then x_k ≡ −1, u_k ≡ p_N is a closed-loop sequence (D0.8). Moreover J_N(x_{k+1},u_{k+1}) = J_N(x_{k+1},u_k⁺) and ℓ(x_k,u_k 0) = 0 for every k.

---

## 7. Theorem 4 — exact condition for robust (min-max) MPC

**D4 (robust problem and feedback policies).**
```lean
structure RobustProblem (X U W : Type*) where
  f   : X → U → W → X
  Z   : Set (X × U)
  Wd  : X → U → Set W                       -- disturbance set W(x,u)
  Wne : ∀ x u, (x, u) ∈ Z → (Wd x u).Nonempty
  ℓ   : X → U → ℝ
  Vf  : X → ℝ
  Xf  : Set X

universe u v w
inductive Policy {X : Type u} {U : Type v} {W : Type w}
    (P : RobustProblem X U W) : ℕ → X → Type (max u v w)
  | leaf {x : X} (hx : x ∈ P.Xf) : Policy P 0 x
  | node {N : ℕ} {x : X} (u : U) (hu : (x, u) ∈ P.Z)
      (σ : ∀ w, w ∈ P.Wd x u → Policy P N (P.f x u w)) : Policy P (N + 1) x
```
- Succ(x,u) = { f(x,u,w) : w ∈ W(x,u) } and R^r = ⋃_{(x,u) ∈ Z} Succ(x,u).
- *Worst-case cost* J : Policy N x → EReal:
  - J(leaf) = V_f(x);
  - J(node u σ) = ℓ(x,u) + ⨆_{w ∈ W(x,u)} J(σ w).

  Every policy has J > −∞.
- V^r_N(x) = ⨅_{π : Policy N x} J(π), and X^r_N = { x : Policy N x is nonempty }. For N ≥ 1, the *first input* of π = node u σ is u.
- RS_N (N ≥ 1): for every x, every π = node u σ ∈ Policy N x with J(π) < ⊤, every w ∈ W(x,u) and every δ > 0, there is π′ ∈ Policy N (f(x,u,w)) with J(π′) ≤ J(π) − ℓ(x,u) + δ.
- Σ_N (N ≥ 1): ∀(x,u) ∈ Z, ⨆_{w ∈ W(x,u)} V^r_N(f(x,u,w)) ≤ ⨆_{w ∈ W(x,u)} V^r_{N−1}(f(x,u,w)).
- P_N (N ≥ 1): ∀y ∈ R^r, V^r_N(y) ≤ V^r_{N−1}(y).
- RSF_N (N ≥ 1): ∀(x,u) ∈ Z, Succ(x,u) ⊆ X^r_{N−1} ⇒ Succ(x,u) ⊆ X^r_N.
- A *disturbance rule* is ω : ℕ → X → U → W with ω_k(x,u) ∈ W(x,u) whenever (x,u) ∈ Z.

**Theorem 4.**
- **4.0** *(Robust Bellman.)* V^r_{N+1}(x) = ⨅_{u : (x,u) ∈ Z} ( ℓ(x,u) + ⨆_{w ∈ W(x,u)} V^r_N(f(x,u,w)) ).
- **4.1** RS_N ⇔ Σ_N.
- **4.2** P_N ⇒ Σ_N. Suppose there is g : X → U → X with Succ(x,u) = {g(x,u)} for all (x,u) ∈ Z. Then Σ_N ⇔ P_N, and RS_N ⇔ S_N(P_g), where P_g = (X, U, g, Z, ℓ, V_f, X_f). In general Σ_N does not imply P_N (controls C4.1 and C4.2).
- **4.3** Σ_N ⇒ (∀x, V^r_{N+1}(x) ≤ V^r_N(x)) ⇒ Σ_{N+1}. Hence RS_N ⇒ RS_{N+1}.
- **4.4** *(Closed loop.)* Let N ≥ 1. For sequences x_k and π_k ∈ Policy N x_k, u_k denotes the first input of π_k.
  - (i) Assume RS_N. Fix x_0, π_0 ∈ Policy N x_0 with J(π_0) < ⊤, a disturbance rule ω, and ε with all ε_k > 0. Then there are sequences x_k and π_k ∈ Policy N x_k that start at x_0 and π_0 and satisfy, for every k:
    - x_{k+1} = f(x_k, u_k, ω_k(x_k,u_k));
    - J(π_{k+1}) ≤ J(π_k) − ℓ(x_k,u_k) + ε_k.
  - (ii) Let ε have all ε_k > 0, and let x_k and π_k ∈ Policy N x_k be sequences with J(π_0) < ⊤ such that, for every k, x_{k+1} = f(x_k,u_k,w_k) for some w_k ∈ W(x_k,u_k), and J(π_{k+1}) ≤ J(π_k) − ℓ(x_k,u_k) + ε_k. Then:
    - for all k and K: (x_k,u_k) ∈ Z, x_k ∈ X^r_N, and Σ_{k<K} ℓ(x_k,u_k) ≤ J(π_0) − J(π_K) + Σ_{k<K} ε_k;
    - if ℓ ≥ 0, V_f ≥ 0 and ε is summable: k ↦ ℓ(x_k,u_k) is summable, and σ(x_k) → 0 for every σ : X → ℝ with σ ≥ 0 and σ(x) ≤ ℓ(x,u) for all (x,u) ∈ Z.
  - (iii) If RS_N fails, there are x_0, π_0 = node u_0 σ_0 ∈ Policy N x_0 with J(π_0) < ⊤, w_0 ∈ W(x_0,u_0) and ε_0 > 0 such that no π_1 ∈ Policy N (f(x_0,u_0,w_0)) satisfies J(π_1) ≤ J(π_0) − ℓ(x_0,u_0) + ε_0.
- **4.5** If ℓ ≡ 0 and V_f ≡ 0, then Σ_N ⇔ RSF_N.

---

## 8. Theorem 5 — exponential horizons; complexity of robust recursive feasibility

**D5.1 (finite robust feasibility system).**
```lean
structure FinRobust (X : Type*) [Fintype X] [DecidableEq X] where
  succ : X → Finset (Finset X)     -- the successor sets Succ(x,u), one per input u
  ne   : ∀ x, ∀ S ∈ succ x, S.Nonempty
  Xf   : Finset X
```
- CPre(Y) = { x : ∃S ∈ succ(x), S ⊆ Y }. X_0 = X_f and X_{N+1} = CPre(X_N).
- RSF_N (N ≥ 1) :⇔ ∀x ∀S ∈ succ(x), S ⊆ X_{N−1} ⇒ S ⊆ X_N.
- N^r_S = min { N ≥ 1 : RSF_N } ∈ ℕ∞, and n = |X|.
- *Nominal:* every S ∈ succ(x) is a singleton. Then R = ⋃_x ⋃_{S ∈ succ(x)} S, m = |R| and Y_N = X_N ∩ R.
- *Remark (not a Lean target).* This is Theorem 4 with ℓ ≡ 0, V_f ≡ 0, finite X and finite disturbance sets, with every input identified with its successor set.

**D5.2 (dual-rail counter C_k, k ≥ 1).** The states are Fin k × Bool, with p_i = (i, true) ("bit i is 1") and q_i = (i, false) ("bit i is 0"). Let enc(c) = { (i, testBit c i) : i < k }.
- succ(p_i) = { {p_0,…,p_{k−1}} } ∪ { {p_i, q_j} : j < i } ∪ { {q_i, p_0,…,p_{i−1}} }.
- succ(q_i) = { {q_i, q_j} : j < i } ∪ { {p_0,…,p_i, q_m} : i < m < k }.
- X_f = enc(0).

**D5.3 (dual-rail system of a Boolean network).** Let m ≥ 1 and G : (Fin m → Bool) → (Fin m → Bool).
- *Terms.* A DNF term is a pair t = (A,B) of finsets of Fin m with A ∪ B ≠ ∅. A vector b satisfies t if b_l = true for l ∈ A and b_l = false for l ∈ B.
- *Presentation.* A DNF presentation of G consists of finite sets of terms Pos_j and Neg_j (j < m) such that for every b:
  - G(b)_j = true ⇔ b satisfies some t ∈ Pos_j;
  - G(b)_j = false ⇔ b satisfies some t ∈ Neg_j.

  Every G has a DNF presentation: the minterms of G form one.
- *Dual-rail system DR.* The states are Fin m × Bool, with:
  - succ((j,true)) = { rails(t) : t ∈ Pos_j } and succ((j,false)) = { rails(t) : t ∈ Neg_j };
  - rails(A,B) = { (l,true) : l ∈ A } ∪ { (l,false) : l ∈ B };
  - enc(b) = { (l, b_l) : l < m } and X_f = enc(b_0).

**Theorem 5.**
- **5.1** RSF_N ⇒ RSF_{N+1}. Some RSF_N with N ≥ 1 holds iff (X_N)_N is eventually constant, and in that case N^r_S ≤ 2^n.
- **5.2** For C_k: X_N = enc(min(N, 2^k − 1)) for every N, and N^r_S(C_k) = 2^k. Here n = 2k, so N^r_S = 2^{n/2}.
- **5.3** A map F : Finset X → Finset X equals CPre of some finite robust feasibility system on X iff F is monotone and F(∅) = ∅.
- **5.4** *(Complexity.)* For explicitly given systems, two questions are PSPACE-complete: whether RSF_N holds for some N, and whether RSF_N holds for a given N written in binary. For nominal systems both are decidable in polynomial time. The combinatorial content formalized here:
  - **5.4a** *(Bounded iteration.)* (∃N ≥ 1, RSF_N) ⇔ RSF_{2^n} ⇔ X_{2^n} = X_{2^n+1}.
  - **5.4b** *(Dual-rail simulation.)* For every DNF presentation of G:
    - CPre(enc b) = enc(G b) for every b;
    - X_N = enc(G^N(b_0)) for every N;
    - (∃N ≥ 1, RSF_N) ⇔ the orbit (G^N(b_0))_N is eventually constant.
  - **5.4c** *(Nominal reduction.)* For nominal systems:
    - Y_{N+1} = Pre_R(Y_N), where Pre_R(Y) = { x ∈ R : ∃{y} ∈ succ(x), y ∈ Y };
    - Pre_R preserves arbitrary unions;
    - RSF_N ⇔ Y_{N−1} ⊆ Y_N for N ≥ 1.

  Only 5.4a–5.4c are Lean targets. The complexity classification itself is outside the Lean development, since Mathlib provides no space-bounded complexity classes.
- **5.5** *(Nominal contrast.)*
  - (a) For nominal systems, if RSF_N holds for some N, then N^r_S ≤ 2^m.
  - (b) *Wielandt system W_n* (n ≥ 2): X = Fin n, succ(i) = { {i+1} } for i ≤ n − 2, succ(n−1) = { {0}, {1} } and X_f = {0}. Then N^r_S(W_n) = (n−1)² + 1.
  - (c) *(Classical; cited, outside the Lean development.)* For nominal systems with N^r_S < ∞, N^r_S ≤ (n−1)² + 2, by the index bound for Boolean matrices (Heap–Lynn 1964; Schwarz 1970).

---

## 9. Theorem 6 — sampled-data MPC

**D6.1 (abstract time-invariant control system).** Signals form one type with a duration, which avoids dependent types indexed by durations.
```lean
open NNReal

structure CTSystem (X : Type*) (Sig : Type*) where
  dur     : Sig → ℝ≥0
  nil     : Sig
  app     : Sig → Sig → Sig                 -- concatenation u ⊕ v
  dur_nil : dur nil = 0
  dur_app : ∀ u v, dur (app u v) = dur u + dur v
  eq_nil  : ∀ u, dur u = 0 → u = nil
  split   : ∀ w (s t : ℝ≥0), dur w = s + t →
              ∃! p : Sig × Sig, dur p.1 = s ∧ dur p.2 = t ∧ app p.1 p.2 = w
  φ       : X → Sig → X                     -- state reached after the signal
  φ_nil   : ∀ x, φ x nil = x
  φ_app   : ∀ x u v, φ x (app u v) = φ (φ x u) v
  adm     : X → Sig → Prop                  -- constraints along the trajectory
  adm_nil : ∀ x, adm x nil
  adm_app : ∀ x u v, adm x (app u v) ↔ adm x u ∧ adm (φ x u) v
  c       : X → Sig → ℝ                     -- running cost
  c_nil   : ∀ x, c x nil = 0
  c_app   : ∀ x u v, c x (app u v) = c x u + c (φ x u) v
  Vf      : X → ℝ
  Xf      : Set X
```

**D6.2.** For T ≥ 0:
- A_T(x) = { u : dur u = T ∧ adm x u ∧ φ(x,u) ∈ X_f };
- J_T(x,u) = c(x,u) + V_f(φ(x,u));
- V_T(x) = ⨅_{u ∈ A_T(x)} J_T(x,u) ∈ EReal;
- R_t = { φ(x,u) : dur u = t ∧ adm x u }.

**D6.3.**
- *Sampled shift property*, for 0 < δ ≤ T: SH(T,δ) holds iff for all x and all u′, u″ with dur u′ = δ, dur u″ = T − δ and u′ ⊕ u″ ∈ A_T(x), and for all η > 0, there is v ∈ A_T(φ(x,u′)) with J_T(φ(x,u′),v) ≤ J_T(x, u′⊕u″) − c(x,u′) + η.
- *Diagonal condition*, for α, β, δ ≥ 0: Λ_δ(α,β) :⇔ ∀y ∈ R_β, V_{α+δ}(y) ≤ V_α(y).

**D6.4 (rotation example ROT(ε, a, cost), with 0 < ε < 1 and 0 < a < 1).** X = ℂ, identified with the plane ℝ².
- *Signals of duration t:* measurable u : ℝ → ℝ with |u(τ)| ≤ ε for all τ and u(τ) = 0 for τ ∉ [0,t). Concatenation is (u ⊕ v)(τ) = u(τ) for τ < dur u and v(τ − dur u) otherwise.
- *Flow:* φ(z,u) = exp(2πi (t + ∫u)) · z with t = dur u. (Remark, not a Lean target: this is the solution at time t of ż = 2πi(1 + u(t)) z, i.e. of ẋ = 2π(1 + u(t)) J x on ℝ² with J the rotation by 90°.)
- *Data:* adm ≡ True; X_f = { r · exp(2πiθ) : r ≥ 0, 0 ≤ θ ≤ a } (a closed sector); V_f ≡ 0.
- *Costs:* either (i) c ≡ 0, or (ii) c(z,u) = ∫ u².
- *Constants:* T_c = (1 − a)/(2ε) and D_ε = ⋃_{m ≥ 1} [m/(1+ε), m/(1−ε)].

**Theorem 6.**
- **6.0** *(Lemma 6.0.)*
  - (a) V_{s+t}(x) = ⨅ { c(x,u) + V_t(φ(x,u)) : dur u = s, adm x u }.
  - (b) R_{s+t} ⊆ R_t.
  - (c) Λ_δ(α,β) ⇒ Λ_δ(α+γ, β−γ) for 0 ≤ γ ≤ β, and Λ_δ(α,β) ⇒ Λ_δ(α,β′) for β′ ≥ β.
- **6.1** For 0 < δ ≤ T: SH(T,δ) ⇔ ∀y ∈ R_δ, V_T(y) ≤ V_{T−δ}(y), i.e. Λ_δ(T−δ, δ).
- **6.2** For 0 < δ ≤ T ≤ T′: SH(T,δ) ⇒ SH(T′,δ).
- **6.3** For 0 < δ ≤ T and every integer k ≥ 1: SH(T,δ) ⇒ SH(T + (k−1)δ, kδ).
- **6.4** For ROT(ε, a, ·) with either cost:
  - (a) SH(T,m) for every integer m ≥ 1 and every T ≥ m;
  - (b) ¬SH(T,δ) whenever 0 < δ ≤ T < T_c and δ ∉ D_ε; in particular ¬SH(T,1/2) for every T ∈ [1/2, T_c);
  - (c) with cost (i) and 0 < δ ≤ T: SH(T,δ) ⇔ (δ ∈ D_ε ∨ T ≥ T_c).
- **6.5** For 0 < δ ≤ T: if V_δ(y) ≤ V_0(y) for every y ∈ R_T, then SH(T,δ).

---

## 10. Control examples

Each control is a concrete instance with a known outcome. All controls are proved in `Controls.lean`, each in the milestone that §13 assigns to it; `decide` may be used where the definitions involved are computable. They guard the definitions against vacuity: a mis-stated definition fails at least one control.

| ID | System | Facts to prove |
|---|---|---|
| C1.1 | E1 (Theorem 1.5) | (0,N) ∉ 𝒯 for every N; (1,1) ∈ 𝒯; β = (∞, 0, 0, …); S_1 false, S_2 true; N_S = 2, N_T = ∞ |
| C1.2 | LeanMPC paper §9.5: V = {0,1,2,3}, E = {(0,0),(1,2),(2,0),(3,1)}, T = {0,1} | R = {0,1,2}, R_2 = {0,2}, X_1 = {0,2,3}, X_2 = {0,1,2}; 𝒯 = ↑(0,2); β = (2,1,0,0,…); N_S = N_T = 2 |
| C1.3 | 2-cycle: V = {0,1}, E = {(0,1),(1,0)}, T = {0} | 𝒯 = ∅; N_S = N_T = ∞ |
| C1.4 | path: V = {0,1,2,3}, E = {(0,1),(1,2),(2,3)}, T = {3} | 𝒯 = ↑(0,4); β = (4,3,2,1,0,…); N_S = N_T = 4 |
| C2.1 | E1 with N = 2 | Rep_1(2) holds; Rep_2(2) fails; W_2(c,(c,z)) = ∅ |
| C3.1 | system of 3.5 | WTC({0}) holds; CL({0}) fails |
| C3.2 | Example 1 (3.6) | f(−1,0) = −1; f(−1,1/4) = −9/16; f(−9/16,1/4) = −289/65536; f(−289/65536,(17/256)⁴) = 0; X_1 = [−1/2, 1/2] for P[[0,1]] |
| C4.1 | E_R: states x, y_1, y_2, s. Input of x: successors {y_1, y_2}, ℓ = 0. Inputs: y_1 → y_1 (ℓ = 0), y_2 → s (ℓ = 1), s → s (ℓ = 0). X_f = {y_1, y_2, s}; V_f(y_1) = 5, V_f(y_2) = V_f(s) = 0 | V^r_0 = (⊤,5,0,0) and V^r_1 = V^r_2 = (5,5,1,0) on (x, y_1, y_2, s); Σ_1 and RS_1 hold; P_1 fails at y_2 |
| C4.2 | x has one input with successors {y_1, y_2}; y_1, y_2 have no inputs; X_f = {y_2}; ℓ ≡ 0, V_f ≡ 0 | Σ_1 holds; P_1 fails |
| C5.1 | C_1, C_2, C_3 | N^r_S = 2, 4, 8 |
| C5.2 | W_2, W_3, W_4, W_5 | N^r_S = 2, 5, 10, 17 |
| C5.3 | nominal 2-cycle 0 → 1 → 0, X_f = {0} | RSF_N fails for every N ≥ 1 |
| C6.1 | ROT with ε = 1/100, a = 1/2, for each of the two costs | T_c = 25; 1 ∈ D_ε; 1/2 ∉ D_ε; SH(1,1) holds; SH(1,1/2) fails |

Reference values for 3.6(a): q_2 = 1/4 + (1/4)^{1/4} ≈ 0.9571067811, q_3 ≈ 1.2390997641, q_∞ ≈ 1.322350151.

---

## 11. Endpoint map

Every item is one declaration, or a small group of declarations, in namespace `MPC`. The names below are the defaults. A different name may be used if it is recorded in `docs/THEOREM_MAP.md`, together with the file and line.

| Item | Declaration(s) | Module |
|---|---|---|
| Lemma 0(a) | `Problem.adm_append_iff`, `Problem.cost_append` | Basic/Lemma0 |
| Lemma 0(b) | `Problem.value_succ` | Basic/Lemma0 |
| Lemma 0(c) | `Problem.reach_succ_subset`, `Problem.mem_reach_iff` | Basic/Lemma0 |
| D0.2 explicit form | `Problem.adm_iff_explicit`, `Problem.cost_eq_explicit` | Basic/Problem |
| Lemma 1.1(1)–(3) | `rung_succ_right`, `rung_shift`, `trueRungs_isUpSet` | Ladder/Rungs |
| Lemma 1.1(4) | `rung_iff_shiftProp`, `rung_zero_iff_wtc`, `rung_diag_iff` | Ladder/Rungs |
| Lemma 1.1(5) | `wtc_of_terminalLaw`, `terminalLaw_of_wtc_of_attained`, `terminalLaw_of_wtc_of_finite` | Ladder/Rungs |
| 1.1 | `profile_admissible`, `trueRungs_eq_ofProfile`, `ofProfile_profileOf`, `profileOf_ofProfile` | Ladder/Profiles |
| 1.2 | `realisation` | Ladder/Realisation |
| 1.3 | `rung_implication_iff` | Ladder/Realisation |
| 1.4 except (iii) | `onsetS_le_onsetT`, `onsetS_eq_one_iff`, `shiftProp_iff_onsetS_le`, `wtc_iff_onsetT_le`, `Digraph.wtc_iff_terminalLaw` | Ladder/Onsets |
| 1.4(iii) | `onset_pair_realised` | Ladder/Realisation |
| 1.5 | `E1.trueRungs`, `E1.onsets`, `E1.no_terminalLaw`, `E1.feasibleSets`, `onsetS_of_unique` | Ladder/Onsets |
| 2.1–2.2 | `committed_iff`, `warm_descent`, `warm_summable` | Committed |
| 2.3–2.4 | `warm_exists`, `committed_converse` | Committed |
| 2.5–2.6 | `warmClass_antitone`, `warmValue_mono`, `rung_committed_mono`, `rep_one_iff`, `rep_full_iff` | Committed |
| D3 remark | `cl_iff_exists_terminalLaw` | Terminal/Reached |
| 3.1–3.2 | `reachedTerminal_eq`, `cl_imp_wtc`, `wtc_iff_inter_reach`, `wtc_iff_cl_inter_reach` | Terminal/Reached |
| 3.3 | `wtcFamily_sUnion`, `clFamily_sUnion`, `largest_terminal_mono` | Terminal/Reached |
| 3.4–3.5 | `noGain_of_attained`, `gapExample` | Terminal/Reached |
| 3.6 | `Example1.reach_eq`, `Example1.feasible_eq`, `Example1.q_strictMono`, `Example1.q_tendsto`, `Example1.iUnion_feasible`, `Example1.classical`, `Example1.zero_unique_optimal`, `Example1.closedLoop` | Terminal/Example1 |
| D4, J > −∞ | `RobustProblem.Policy.bot_lt_J` | Robust/Policies |
| 4.0–4.1 | `Robust.value_succ`, `Robust.rs_iff_sigma` | Robust/Policies, Robust/MinMax |
| 4.2–4.3 | `Robust.pointwise_imp_sigma`, `Robust.sigma_iff_pointwise_of_det`, `Robust.rs_iff_shiftProp_of_det`, `Robust.sigma_chain`, `Robust.rs_succ` | Robust/MinMax |
| 4.4–4.5 | `Robust.closedLoop_exists`, `Robust.closedLoop_bound`, `Robust.closedLoop_converse`, `Robust.sigma_iff_rsf` | Robust/MinMax |
| 5.1 | `FinRobust.rsf_succ`, `FinRobust.rsf_iff_eventuallyConst`, `FinRobust.onset_le_two_pow` | Robust/Finite |
| 5.2 | `Counter.orbit`, `Counter.onset` | Robust/Counter |
| 5.3 | `FinRobust.cpre_iff_monotone` | Robust/Finite |
| 5.4a | `FinRobust.decision_criterion` | Robust/Finite |
| D5.3, presentations | `DualRail.exists_presentation` | Robust/DualRail |
| 5.4b | `DualRail.cpre_enc`, `DualRail.orbit`, `DualRail.rsf_iff` | Robust/DualRail |
| 5.4c | `Nominal.Y_succ`, `Nominal.preR_sUnion`, `Nominal.rsf_iff` | Robust/Nominal |
| 5.5(a)–(b) | `Nominal.onset_le_two_pow`, `Wielandt.onset` | Robust/Nominal |
| 6.0 | `CT.value_add`, `CT.reach_add_subset`, `CT.diag_shift`, `CT.diag_mono` | Sampled/System |
| 6.1–6.3, 6.5 | `CT.sh_iff`, `CT.sh_mono`, `CT.sh_mul`, `CT.sh_of_terminal` | Sampled/Shift |
| 6.4 | `Rot.sh_nat`, `Rot.not_sh`, `Rot.sh_iff` | Sampled/Rotation |
| Controls | `Controls.C1_1` … `Controls.C6_1` | Controls |

---

## 12. Acceptance criteria and audit

The development is complete when all of the following hold.
1. **Build.** `lake build` succeeds from a clean checkout with the pinned toolchain and the pinned Mathlib revision.
2. **No gaps.** The sources contain no `sorry`, `admit`, `axiom` declarations, `native_decide`, `implemented_by` or `unsafe`.
3. **Axioms.** `scripts/Audit.lean` imports the whole library. For every declaration in §11 it collects the axioms used (`#print axioms`, or `Lean.collectAxioms` in a `run_cmd` loop that fails on any other axiom). Only `propext`, `Classical.choice` and `Quot.sound` may appear.
4. **Statements.** For every item, the Lean type of the endpoint states exactly the item of this specification: same quantifiers, same hypotheses, same conclusion. An endpoint may instead state a strictly stronger result if the item follows from it in one step, by specialising a variable or dropping a hypothesis; `docs/THEOREM_MAP.md` then labels it "stronger" and names that step. Representation changes come with proved equivalence lemmas (§1). `docs/THEOREM_MAP.md` records, for every item, the declaration, file and line, and the equivalence lemmas used.
5. **Controls.** Every control of §10 is proved.
6. **Record.** `docs/VALIDATION.md` records the Lean version, the Mathlib revision, the date, the commands, the output of the audit and the number of declarations audited.
7. **Review.** Every milestone has an independent review in `docs/REVIEW_*.md`, and every finding is resolved or recorded as an accepted decision in `docs/THEOREM_MAP.md`.

---

## 13. Implementation protocol

**Roles.**
- *Leader.* Owns this specification and the milestone plan. It creates the project and assigns one module at a time. It merges a module only when the build, the audit and the controls assigned to its milestone pass.
- *Prover.* Writes definitions and proofs for the assigned module, with auxiliary lemmas as needed.
- *Reviewer.* Works in a separate session and changes no existing file. It compares every endpoint's Lean type with this specification. It checks for added or missing hypotheses, changed quantifiers, vacuous definitions (via the controls) and axioms. It writes its findings to `docs/REVIEW_<milestone>.md`. The Prover links that file from `docs/THEOREM_MAP.md` and does not write review conclusions itself.

**Rules.**
1. Definitions and endpoint statements are fixed by this specification. Proofs, auxiliary definitions and lemmas are free.
2. No endpoint may carry hypotheses beyond those stated: no finiteness, compactness, continuity, sign or decidability assumptions unless the item lists them. Decidability instances are used only for concrete finite instances.
3. A representation change (lists instead of tuples, `Finset` instead of `Set`, ℕ∞-profiles instead of ρ) requires a proved equivalence lemma (§1, §12.4).
4. Every endpoint carries a docstring with its item number, for example `/-- Theorem 2.1 (committed inputs). -/`.
5. Work proceeds module by module. Build after every change, and keep each module compiling before starting the next.

**Milestones.**

| # | Content | Modules | Controls |
|---|---|---|---|
| M1 | D0, Lemma 0, explicit form of D0.2, D0.4–D0.8 | Basic/* | — |
| M2 | D1, Lemma 1.1; Theorem 2; Theorems 3.1–3.5 | Ladder/Rungs, Committed, Terminal/Reached | C3.1 |
| M3 | Theorem 4 | Robust/Policies, Robust/MinMax | C4.1, C4.2 |
| M4 | Theorem 1.1; Theorems 1.4 and 1.5 except 1.4(iii) | Ladder/Profiles, Ladder/Onsets | C1.1–C1.4, C2.1 |
| M5 | Theorems 1.2 and 1.3; Theorem 1.4(iii) | Ladder/Realisation | — |
| M6 | Theorem 3.6 | Terminal/Example1 | C3.2 |
| M7 | Theorem 5 (5.1–5.3, 5.4a–c, 5.5(a)–(b)); presentations of D5.3 | Robust/Finite, Counter, DualRail, Nominal | C5.1–C5.3 |
| M8 | Theorem 6 (6.0–6.3, 6.5), then ROT and 6.4 | Sampled/* | C6.1 |
| M9 | Final check of all controls; audit, THEOREM_MAP, VALIDATION | Controls, scripts, docs | all |
