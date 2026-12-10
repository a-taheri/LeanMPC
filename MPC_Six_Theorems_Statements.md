# Six theorems on model predictive control — statements

Definitions, exact statements and worked examples. The proofs are in *MPC_Six_Theorems_with_Proofs.md*, with the same numbering of theorems and lemmas. The Lean 4 formalisation is in `LeanMPCTheorems/`; `docs/THEOREM_INDEX.md` gives the Lean declarations of the items, and `README.md` explains how to build the project and how the formalisation was developed.

The setting is the abstract setting of Section 2 of *LeanMPC: Machine-Checked Model Predictive Control in Lean* ("the paper" below).

---

## 0. Conventions

- ℕ = {0,1,2,…} and ℕ∞ = ℕ ∪ {∞}; min ∅ = ∞ for onsets and thresholds. Horizons N ∈ ℕ; shift-type properties are defined for N ≥ 1.
- Values V_N(x), V^r_N(x), V_T(x) are extended reals in [−∞,+∞], with inf ∅ = +∞. Worst-case costs lie in (−∞,+∞].
- Plans are sequences u = (u_0,…,u_{N−1}) (empty for N = 0); u_0 is applied first. φ_0(x,u) = x and φ_{i+1}(x,u) = f(φ_i(x,u),u_i).
- Every δ, η, ε in the definitions is a strictly positive real and enters as "≤ … + δ".
- Committed inputs are 0-indexed: v_i = u_{i+1} for 0 ≤ i ≤ b−2.
- Robust problems: W(x,u) ≠ ∅ for (x,u) ∈ Z; policies choose independently for every disturbance (feedback); the worst-case cost uses sup.
- Continuous time: signals of every real duration t ≥ 0, with concatenation and unique splitting at every time; R_t is the set of states reachable in exactly time t.

---

## 1. Common definitions

**D0.1 (problem).** P = (X, U, f, Z, ℓ, V_f, X_f) with f : X×U → X, Z ⊆ X×U, ℓ : X×U → ℝ, V_f : X → ℝ, X_f ⊆ X.

**D0.2 (plans, admissibility, cost, value).**
- A_N(x) = { u ∈ U^N : ∀i<N, (φ_i(x,u),u_i) ∈ Z; φ_N(x,u) ∈ X_f }.
- J_N(x,u) = V_f(φ_N(x,u)) + Σ_{i<N} ℓ(φ_i(x,u),u_i).
- V_N(x) = inf_{A_N(x)} J_N(x,·).
- X_N = { x : A_N(x) ≠ ∅ }.

**D0.3 (reach sets).** R_0 = X, R_{b+1} = { f(x,u) : x ∈ R_b, (x,u) ∈ Z }, and R = R_1.

**D0.4 (terminal law).** A map κ_f : X → U satisfies (4)–(6) on S ⊆ X if every x ∈ S satisfies:
- (4) (x,κ_f(x)) ∈ Z;
- (5) f(x,κ_f(x)) ∈ X_f;
- (6) ℓ(x,κ_f(x)) + V_f(f(x,κ_f(x))) ≤ V_f(x).

**D0.5 (shift property, N ≥ 1).** S_N holds iff ∀x ∀u ∈ A_N(x) ∀δ>0 ∃v ∈ A_N(f(x,u_0)) with J_N(f(x,u_0),v) ≤ J_N(x,u) − ℓ(x,u_0) + δ.

**D0.6 (horizon-N weak terminal condition, N ∈ ℕ).** WTC_N holds iff ∀y ∈ X_f ∩ R_N ∀δ>0 ∃v: (y,v) ∈ Z, f(y,v) ∈ X_f, ℓ(y,v) + V_f(f(y,v)) ≤ V_f(y) + δ. WTC_1 is the weak terminal condition of the paper.

**D0.7 (special classes).**
- *Feasibility-only problem:* ℓ ≡ 0 and V_f ≡ 0. *Strong feasibility at N* is S_N of the feasibility-only version of P.
- *Digraph problem* P(V,E,T) (V finite, E ⊆ V×V, T ⊆ V): X = U = V, f(x,u) = u, Z = E, ℓ ≡ 0, V_f ≡ 0, X_f = T. Its plans are walks.

**D0.8 (closed-loop sequence; Definition 1 of the paper).** Let N ≥ 1 and κ_f : X → U. The shifted plan of u at x is u⁺ = (u_1,…,u_{N−1}, κ_f(φ_N(x,u))). Sequences (x_k) in X and (u_k) in U^N form a closed-loop sequence if, for every k:
- x_{k+1} = f(x_k, u_{k,0}), and
- if u_k⁺ (the shifted plan of u_k at x_k) lies in A_N(x_{k+1}), then u_{k+1} ∈ A_N(x_{k+1}) and J_N(x_{k+1},u_{k+1}) ≤ J_N(x_{k+1},u_k⁺).

**Lemma 0.**
- (a) *Splitting.* For 0 ≤ k ≤ N: u ∈ A_N(x) ⇔ (∀i<k, (φ_i(x,u),u_i) ∈ Z) ∧ (u_k,…,u_{N−1}) ∈ A_{N−k}(φ_k(x,u)); in that case J_N(x,u) = Σ_{i<k} ℓ(φ_i(x,u),u_i) + J_{N−k}(φ_k(x,u),(u_k,…,u_{N−1})).
- (b) *Bellman.* V_{N+1}(x) = inf { ℓ(x,u) + V_N(f(x,u)) : (x,u) ∈ Z }.
- (c) *Reach.* R_{b+1} ⊆ R_b, and s ∈ R_b ⇔ some b-step prefix, admissible for Z, leads from some x_0 to s.

---

## 2. Theorem 1 — completeness of the horizon conditions

**D1.1 (rungs).**
- Λ(a,b) :⇔ ∀s ∈ R_b, V_{a+1}(s) ≤ V_a(s), for a, b ∈ ℕ.
- Ω = { (a,N) ∈ ℕ × ℕ : a ≤ N }, ordered componentwise.
- 𝒯(P) = { (a,N) ∈ Ω : Λ(a,N−a) } is the set of true rungs.
- U ⊆ Ω is an *up-set* if p ∈ U, q ∈ Ω and p ≤ q imply q ∈ U. The principal up-set of p is ↑p = { q ∈ Ω : p ≤ q }.

**D1.2 (profiles).**
- β_a(P) = min { b ∈ ℕ : Λ(a,b) } ∈ ℕ∞.
- β : ℕ → ℕ∞ is *admissible* if, for every a, β_a ≠ ∞ ⇒ β_{a+1} ≤ max(β_a − 1, 0).
- U_β = { (a,N) ∈ Ω : β_a ≤ N − a }. For U ⊆ Ω, β^U_a = min { N − a : (a,N) ∈ U } ∈ ℕ∞.
- Notation: ρ_a = β_a − 1 ∈ {−1,0,1,…} ∪ {∞}. In this notation β is admissible iff ρ_a < ∞ ⇒ ρ_{a+1} ≤ max(ρ_a − 1, −1) for every a, and U_β = { (a,N) ∈ Ω : N − a > ρ_a }.

**D1.3 (onsets).** N_S = min { N ≥ 1 : S_N } and N_T = min { N ≥ 1 : WTC_N }, in ℕ∞.

**Lemma 1.1.**
- (1) Λ(a,b) ⇒ Λ(a,b+1).
- (2) For b ≥ 1: Λ(a,b) ⇒ Λ(a+1,b−1).
- (3) 𝒯(P) is an up-set.
- (4) For N ≥ 1, (N−1,N) ∈ 𝒯 ⇔ S_N. For N ∈ ℕ, (0,N) ∈ 𝒯 ⇔ WTC_N, and (N,N) ∈ 𝒯 ⇔ (∀x, V_{N+1}(x) ≤ V_N(x)).
- (5) If some κ_f satisfies (4)–(6) on X_f ∩ R_N, then WTC_N holds. Conversely, suppose that WTC_N holds, that some map X → U exists (U ≠ ∅ or X = ∅), and that, for every y ∈ X_f ∩ R_N, the infimum of { ℓ(y,v) + V_f(f(y,v)) : (y,v) ∈ Z, f(y,v) ∈ X_f } is attained; then some κ_f satisfies (4)–(6) on X_f ∩ R_N. In particular, if U is finite and nonempty, WTC_N implies that some κ_f satisfies (4)–(6) on X_f ∩ R_N.

**Theorem 1.**
- **1.1** *(Shape.)*
  - (i) β(P) is admissible, and 𝒯(P) = U_{β(P)}.
  - (ii) For every up-set U: β^U is admissible and U_{β^U} = U.
  - (iii) For every admissible β: U_β is an up-set and β^{U_β} = β.
- **1.2** *(Realisation.)* For every up-set U ⊆ Ω there is a finite digraph problem P with 𝒯(P) = U.
- **1.3** *(No further implications.)* For p, q ∈ Ω the following are equivalent: (i) p ≤ q; (ii) for every problem P, p ∈ 𝒯(P) ⇒ q ∈ 𝒯(P); (iii) for every finite digraph problem P, p ∈ 𝒯(P) ⇒ q ∈ 𝒯(P).
- **1.4** *(Onsets.)*
  - (i) N_S ≤ N_T, and N_S = 1 ⇔ N_T = 1.
  - (ii) For N ≥ 1: S_N ⇔ N_S ≤ N, and WTC_N ⇔ N_T ≤ N.
  - (iii) For all p, q ∈ ℕ∞ with 1 ≤ p ≤ q and (p = 1 ⇒ q = 1), some finite digraph problem has N_S = p and N_T = q.
  - (iv) For finite digraph problems and N ∈ ℕ: WTC_N ⇔ some κ_f satisfies (4)–(6) on X_f ∩ R_N.
- **1.5** *(Two states suffice; one does not.)* Let E1 = P({c,z}, E, {z}) with E = {(c,c), (c,z), (z,c)}.
  - (i) 𝒯(E1) = { (a,N) ∈ Ω : a ≥ 1 }, N_S = 2 and N_T = ∞.
  - (ii) For every N ≥ 1, z ∈ X_f ∩ R_N, and no κ_f satisfies (4) and (5) at z.
  - (iii) X_1 = {c}; the one-step plan (z) lies in A_1(c); z ∉ X_1; and X_N = {c,z} for every N ≥ 2.
  - (iv) Every problem with exactly one state has N_S ∈ {1, ∞}.

---

## 3. Theorem 2 — committed inputs (suboptimal MPC)

**D2.** Let a ∈ ℕ, b ≥ 1 and N = a + b.
- **Rep_b(N):** ∀x ∀u ∈ A_N(x) ∀δ>0 ∃v ∈ A_N(f(x,u_0)) with v_i = u_{i+1} (0 ≤ i ≤ b−2) and J_N(f(x,u_0),v) ≤ J_N(x,u) − ℓ(x,u_0) + δ.
- **Warm class.** W_b(x,p) = { q ∈ A_N(f(x,p_0)) : q_i = p_{i+1}, 0 ≤ i ≤ b−2 }, and B_b(x,p) = inf_{W_b(x,p)} J_N(f(x,p_0),·).
- **b-warm ε-sequence**, for reals ε_k > 0: p_0 ∈ A_N(x_0), and for every k: x_{k+1} = f(x_k,p_{k,0}), p_{k+1} ∈ W_b(x_k,p_k) and J_N(x_{k+1},p_{k+1}) ≤ B_b(x_k,p_k) + ε_k.

**Theorem 2.**
- **2.1** Λ(a,b) ⇔ Rep_b(N).
- **2.2** If Λ(a,b) holds, every b-warm ε-sequence satisfies p_k ∈ A_N(x_k) and J_N(x_{k+1},p_{k+1}) ≤ J_N(x_k,p_k) − ℓ(x_k,p_{k,0}) + ε_k for every k; hence Σ_{k<K} ℓ(x_k,p_{k,0}) ≤ J_N(x_0,p_0) − J_N(x_K,p_K) + Σ_{k<K} ε_k for every K. If moreover ℓ, V_f ≥ 0 and Σ_k ε_k < ∞, then Σ_k ℓ(x_k,p_{k,0}) < ∞, ℓ(x_k,p_{k,0}) → 0, and σ(x_k) → 0 for every σ : X → [0,∞) with σ(x) ≤ ℓ(x,u) on Z.
- **2.3** If Λ(a,b) holds and V_{a+1}(s) > −∞ for every s ∈ R_b, then for every x_0, every p_0 ∈ A_N(x_0) and every sequence of reals ε_k > 0 there is a b-warm ε-sequence starting at (x_0,p_0). The hypothesis on V_{a+1} holds if ℓ, V_f ≥ 0 or if U is finite.
- **2.4** If Λ(a,b) fails, there are x, p ∈ A_N(x) and η > 0 such that W_b(x,p) = ∅ or every q ∈ W_b(x,p) has J_N(f(x,p_0),q) ≥ J_N(x,p) − ℓ(x,p_0) + η.
- **2.5** For 1 ≤ b′ ≤ b ≤ N: W_b(x,p) ⊆ W_{b′}(x,p), B_{b′}(x,p) ≤ B_b(x,p), and Λ(N−b,b) ⇒ Λ(N−b′,b′).
- **2.6** Rep_1(N) ⇔ S_N, and Rep_N(N) ⇔ WTC_N.

---

## 4. Theorem 3 — reached terminal states

**D3.** Fix X, U, f, Z, ℓ and V_f; P[S] is the problem with terminal set S ⊆ X.
- Γ_S(y) = { ℓ(y,v) + V_f(f(y,v)) : (y,v) ∈ Z, f(y,v) ∈ S }.
- WTC(S) :⇔ ∀y ∈ S ∩ R: inf Γ_S(y) ≤ V_f(y).
- CL(S) :⇔ ∀y ∈ S ∃γ ∈ Γ_S(y): γ ≤ V_f(y). If some map X → U exists, CL(S) holds iff some κ_f satisfies (4)–(6) on S for P[S].
- 𝒲 = { S : WTC(S) }, 𝒞 = { S : CL(S) }, W* = ⋃𝒲 and C* = ⋃𝒞.

**Theorem 3.**
- **3.1** For every S ⊆ X, every N ≥ 1 and every x, P[S] and P[S ∩ R_N] have the same admissible plans at x, the same costs and the same value V_N(x); the same holds for P[S] and P[S ∩ R].
- **3.2** CL(S) ⇒ WTC(S), and WTC(S) ⇔ WTC(S ∩ R). If inf Γ_S(y) is attained for every y ∈ S ∩ R with Γ_S(y) ≠ ∅ (in particular if U is finite), then WTC(S) ⇔ CL(S ∩ R).
- **3.3** 𝒲 and 𝒞 are closed under arbitrary unions; W* ∈ 𝒲, C* ∈ 𝒞 and C* ⊆ W*. For every S ∈ 𝒲 and N ≥ 1: X_N(P[S]) ⊆ X_N(P[W*]) and V_N(P[S]) ≥ V_N(P[W*]); likewise for 𝒞 and C*.
- **3.4** If inf Γ_{W*}(y) is attained for every y ∈ W* ∩ R, then W* ∩ R = C* ∩ R, and for every N ≥ 1, P[W*] and P[C*] have the same admissible plans, costs and values.
- **3.5** For X = {0}, U = ℝ, f ≡ 0, Z = { (0,u) : u > 0 }, ℓ(0,u) = u and V_f ≡ 0: W* = {0}, C* = ∅, and for every N ≥ 1, X_N(P[W*]) = {0} and X_N(P[C*]) = ∅.
- **3.6** *(Example 1 of the paper.)* X = U = ℝ, Z = { (x,u) : 0 ≤ u ≤ 1/4 }, f(x,u) = −(x² − u)², ℓ(x,u) = u², V_f ≡ 0. Let q_1 = 1/4 and q_{N+1} = 1/4 + q_N^{1/4}.
  - (a) R = (−∞,0], so for S = [0,1], S ∩ R = {0}. For P[[0,1]] and every N ≥ 1: X_N = [−√q_N, √q_N]. The sequence (q_N) is strictly increasing and converges to the unique positive root q_∞ of q = 1/4 + q^{1/4}, and ⋃_{N≥1} X_N = (−√q_∞, √q_∞).
  - (b) CL(ℝ) holds with κ_f ≡ 0, and W* = C* = ℝ. For P[ℝ] and every N ≥ 1: X_N = ℝ, V_N ≡ 0, and for every x the zero plan is the unique u ∈ A_N(x) with J_N(x,u) = V_N(x).
  - (c) For P[[0,1]], κ_f ≡ 0 and every N ≥ 4, let p_N = (0,…,0, 1/4, 1/4, (17/256)⁴) with N − 3 leading zeros. Then x_k ≡ −1, u_k ≡ p_N is a closed-loop sequence (D0.8), with J_N(x_{k+1},u_{k+1}) = J_N(x_{k+1},u_k⁺) and ℓ(x_k,u_{k,0}) = 0 for every k.

---

## 5. Theorem 4 — robust (min-max) MPC

**D4.** P^r = (X, U, f, Z, W, ℓ, V_f, X_f) with f : X × U × W → X and W(x,u) ≠ ∅ for (x,u) ∈ Z.
- Succ(x,u) = { f(x,u,w) : w ∈ W(x,u) }, and R^r = ⋃_{(x,u)∈Z} Succ(x,u).
- **Policies.** Π_0(x) = {∅} if x ∈ X_f, otherwise ∅. Π_{N+1}(x) = { (u,σ) : (x,u) ∈ Z, ∀w ∈ W(x,u): σ(w) ∈ Π_N(f(x,u,w)) }. The first input of π = (u,σ) is u.
- **Costs and values.** J_0(x,∅) = V_f(x); J_{N+1}(x,(u,σ)) = ℓ(x,u) + sup_w J_N(f(x,u,w),σ(w)). Every policy has J_N(x,π) > −∞. V^r_N(x) = inf_{Π_N(x)} J_N(x,·) and X^r_N = { x : Π_N(x) ≠ ∅ }.
- **RS_N (N ≥ 1):** ∀x ∀(u,σ) ∈ Π_N(x) with J_N(x,(u,σ)) < ∞, ∀w ∈ W(x,u), ∀δ>0, ∃π′ ∈ Π_N(f(x,u,w)) with J_N(f(x,u,w),π′) ≤ J_N(x,(u,σ)) − ℓ(x,u) + δ.
- **Σ_N (N ≥ 1):** ∀(x,u) ∈ Z: sup_{y∈Succ(x,u)} V^r_N(y) ≤ sup_{y∈Succ(x,u)} V^r_{N−1}(y).
- **P_N (N ≥ 1):** ∀y ∈ R^r: V^r_N(y) ≤ V^r_{N−1}(y).
- **RSF_N (N ≥ 1):** ∀(x,u) ∈ Z: Succ(x,u) ⊆ X^r_{N−1} ⇒ Succ(x,u) ⊆ X^r_N.

**Theorem 4.**
- **4.0** V^r_{N+1}(x) = inf_{(x,u)∈Z} [ℓ(x,u) + sup_{y∈Succ(x,u)} V^r_N(y)].
- **4.1** RS_N ⇔ Σ_N.
- **4.2** P_N ⇒ Σ_N. If all successor sets are singletons, Succ(x,u) = {g(x,u)} for (x,u) ∈ Z, then Σ_N ⇔ P_N, and RS_N ⇔ S_N of the nominal problem (X, U, g, Z, ℓ, V_f, X_f). There are finite problems with Σ_N and not P_N, both feasibility-only and with finite costs (Examples C4.2 and C4.1).
- **4.3** Σ_N ⇒ (∀x, V^r_{N+1}(x) ≤ V^r_N(x)) ⇒ Σ_{N+1}. Hence RS_N ⇒ RS_{N+1}.
- **4.4** *(Closed loop.)* Let N ≥ 1 and let (ε_k) be positive reals; u_k denotes the first input of π_k. A *disturbance rule* is a family ω_k with ω_k(x,u) ∈ W(x,u) for (x,u) ∈ Z and k ∈ ℕ.
  - (i) Assume RS_N. For every x_0, every π_0 ∈ Π_N(x_0) with J_N(x_0,π_0) < ∞ and every disturbance rule ω, there are π_k ∈ Π_N(x_k), starting at π_0, with x_{k+1} = f(x_k,u_k,ω_k(x_k,u_k)) and J_N(x_{k+1},π_{k+1}) ≤ J_N(x_k,π_k) − ℓ(x_k,u_k) + ε_k for every k.
  - (ii) Let π_k ∈ Π_N(x_k) with J_N(x_0,π_0) < ∞, and suppose that, for every k, x_{k+1} = f(x_k,u_k,w_k) for some w_k ∈ W(x_k,u_k) and the inequality of (i) holds. Then (x_k,u_k) ∈ Z, x_k ∈ X^r_N and Σ_{k<K} ℓ(x_k,u_k) ≤ J_N(x_0,π_0) − J_N(x_K,π_K) + Σ_{k<K} ε_k for all k and K. If ℓ, V_f ≥ 0 and Σ_k ε_k < ∞, then Σ_k ℓ(x_k,u_k) < ∞ and σ(x_k) → 0 for every σ : X → [0,∞) with σ ≤ ℓ on Z.
  - (iii) If RS_N fails, there are x_0, π_0 ∈ Π_N(x_0) with J_N(x_0,π_0) < ∞, w_0 ∈ W(x_0,u_0) and ε_0 > 0 such that no π_1 ∈ Π_N(f(x_0,u_0,w_0)) satisfies J_N(f(x_0,u_0,w_0),π_1) ≤ J_N(x_0,π_0) − ℓ(x_0,u_0) + ε_0.
- **4.5** If ℓ ≡ 0 and V_f ≡ 0: Σ_N ⇔ RSF_N.

---

## 6. Theorem 5 — exponential horizons and PSPACE

**D5.1 (finite robust feasibility system).**
- Data: a finite set X (n = |X|); for each x a finite list of non-empty sets Succ(x,u) ⊆ X, u ∈ U(x); a set X_f ⊆ X.
- Feasible sets: X_0 = X_f and X_{N+1} = CPre(X_N) = { x : ∃u ∈ U(x), Succ(x,u) ⊆ X_N }.
- RSF_N (N ≥ 1): ∀x ∀u: Succ(x,u) ⊆ X_{N−1} ⇒ Succ(x,u) ⊆ X_N. N^r_S = min { N ≥ 1 : RSF_N }.
- *Nominal:* all |Succ(x,u)| = 1. For nominal systems, R = ⋃_{x,u} Succ(x,u), m = |R| and Y_N = X_N ∩ R.

**D5.2 (counter C_k, k ≥ 1).**
- States p_i, q_i (0 ≤ i < k). enc(c) = { p_i : bit_i(c) = 1 } ∪ { q_i : bit_i(c) = 0 }.
- Successor sets of p_i: {p_0,…,p_{k−1}}; {p_i, q_j} for j < i; {q_i, p_0,…,p_{i−1}}.
- Successor sets of q_i: {q_i, q_j} for j < i; {p_0,…,p_i, q_m} for i < m < k.
- X_f = enc(0).

**D5.3 (dual-rail system of a Boolean network).** Let m ≥ 1 and G : {0,1}^m → {0,1}^m.
- *Terms.* A DNF term is a pair t = (A,B) of subsets of {0,…,m−1} with A ∪ B ≠ ∅; a vector b satisfies t if b_l = 1 for l ∈ A and b_l = 0 for l ∈ B.
- *Presentation.* A DNF presentation of G consists of finite sets of terms Pos_j and Neg_j (j < m) such that, for every b, G(b)_j = 1 iff b satisfies some t ∈ Pos_j, and G(b)_j = 0 iff b satisfies some t ∈ Neg_j. Every G has a DNF presentation: the minterms of G form one.
- *Dual-rail system DR.* States (j,1) and (j,0) for j < m. The successor sets of (j,1) are the sets rails(t), t ∈ Pos_j, and those of (j,0) are the sets rails(t), t ∈ Neg_j, where rails(A,B) = { (l,1) : l ∈ A } ∪ { (l,0) : l ∈ B }. enc(b) = { (l,b_l) : l < m } and X_f = enc(b_0).

**D5.4 (decision problems; the input lists X, all successor sets and X_f explicitly).**
- ROB-RF: does RSF_N hold for some N ≥ 1?
- ROB-RF-bin: given N in binary, does RSF_N hold?
- NOM-RF and NOM-RF-bin: the same questions for nominal systems.

**Theorem 5.**
- **5.1** RSF_N ⇒ RSF_{N+1}. (∃N ≥ 1, RSF_N) ⇔ (X_N) is eventually constant. If RSF_N holds for some N ≥ 1, then N^r_S ≤ 2^n.
- **5.2** For C_k: X_N = enc(min(N, 2^k − 1)) for every N, and N^r_S(C_k) = 2^k = 2^{n/2} (here n = 2k).
- **5.3** A map F : 2^X → 2^X is CPre of some finite robust feasibility system on X iff F is monotone (Y ⊆ Y′ ⇒ F(Y) ⊆ F(Y′)) and F(∅) = ∅.
- **5.4** ROB-RF and ROB-RF-bin are PSPACE-complete. NOM-RF and NOM-RF-bin are in P. The combinatorial components:
  - **5.4a** (∃N ≥ 1, RSF_N) ⇔ RSF_{2^n} ⇔ X_{2^n} = X_{2^n+1}.
  - **5.4b** *(Dual-rail simulation.)* For every DNF presentation of G, the system DR satisfies CPre(enc b) = enc(G b) for every b. Hence X_N = enc(G^N(b_0)) for every N, and (∃N ≥ 1, RSF_N) ⇔ the sequence (G^N(b_0))_N is eventually constant.
  - **5.4c** *(Nominal reduction.)* For nominal systems: Y_{N+1} = Pre_R(Y_N), where Pre_R(Y) = { x ∈ R : some successor of x lies in Y }; Pre_R preserves arbitrary unions; and RSF_N ⇔ Y_{N−1} ⊆ Y_N for N ≥ 1.
- **5.5** *(Nominal contrast.)*
  - (a) For nominal systems: if RSF_N holds for some N ≥ 1, then N^r_S ≤ 2^m.
  - (b) *Wielandt system W_n* (n ≥ 2): X = {0,…,n−1}; Succ(i,·) = {i+1} for 0 ≤ i ≤ n−2; the state n−1 has two inputs, with Succ = {0} and Succ = {1}; X_f = {0}. Then N^r_S(W_n) = (n−1)² + 1.

*Remark.* For nominal systems with N^r_S < ∞, N^r_S ≤ (n−1)² + 2, by the bound (n−1)² + 1 on the index of convergence of n × n Boolean matrices (Heap and Lynn, SIAM J. Appl. Math. 14 (1966) 610–639; Schwarz, Czechoslovak Math. J. 20 (1970) 632–679).

---

## 7. Theorem 6 — sampled-data MPC

**D6.1 (abstract time-invariant control system).** Data:
- X; for each t ∈ ℝ_{≥0} a set 𝒰_t; concatenation ⊕ : 𝒰_s × 𝒰_t → 𝒰_{s+t}, bijective onto 𝒰_{s+t} (unique splitting); 𝒰_0 = {∅};
- a state map φ(x,u) with φ(x,∅) = x and φ(x,u⊕v) = φ(φ(x,u),v);
- admissibility 𝒜 with 𝒜(x,∅) and 𝒜(x,u⊕v) ⇔ 𝒜(x,u) ∧ 𝒜(φ(x,u),v);
- a cost c with c(x,∅) = 0 and c(x,u⊕v) = c(x,u) + c(φ(x,u),v);
- V_f : X → ℝ and X_f ⊆ X.

**D6.2.**
- A_T(x) = { u ∈ 𝒰_T : 𝒜(x,u), φ(x,u) ∈ X_f }.
- J_T(x,u) = c(x,u) + V_f(φ(x,u)), and V_T = inf_{A_T} J_T.
- R_t = { φ(x,u) : x ∈ X, u ∈ 𝒰_t, 𝒜(x,u) }.

**D6.3.**
- *Sampled shift property*, for 0 < δ ≤ T: SH(T,δ) :⇔ ∀x ∀u′ ∈ 𝒰_δ ∀u″ ∈ 𝒰_{T−δ} with u′ ⊕ u″ ∈ A_T(x), ∀η > 0, ∃v ∈ A_T(φ(x,u′)) with J_T(φ(x,u′),v) ≤ J_T(x,u′⊕u″) − c(x,u′) + η.
- *Diagonal condition*, for α, β, δ ≥ 0: Λ_δ(α,β) :⇔ ∀y ∈ R_β, V_{α+δ}(y) ≤ V_α(y).

**D6.4 (rotation example ROT(ε,a,cost), 0 < ε < 1, 0 < a < 1).**
- State space X = ℂ, the plane ℝ²; no state constraints (𝒜 ≡ true).
- Signals of duration t: measurable u : [0,t) → [−ε,ε], with concatenation by juxtaposition.
- Flow: φ(z,u) = exp(2πi(t + ∫₀ᵗ u)) · z, the solution at time t of ż = 2πi(1 + u(t)) z, i.e. of ẋ = 2π(1 + u(t)) J x on ℝ² with J the rotation by 90°.
- Terminal data: X_f = { r · exp(2πiθ) : r ≥ 0, 0 ≤ θ ≤ a } (a closed sector) and V_f ≡ 0.
- Costs: either (i) c ≡ 0, or (ii) c(z,u) = ∫₀ᵗ u².
- Constants: T_c = (1−a)/(2ε) and D_ε = ⋃_{m≥1} [m/(1+ε), m/(1−ε)].

**Theorem 6.**
- **6.0**
  - (a) V_{s+t}(x) = inf { c(x,u) + V_t(φ(x,u)) : u ∈ 𝒰_s, 𝒜(x,u) }.
  - (b) R_{s+t} ⊆ R_t.
  - (c) Λ_δ(α,β) ⇒ Λ_δ(α+γ, β−γ) for 0 ≤ γ ≤ β, and Λ_δ(α,β) ⇒ Λ_δ(α,β′) for β′ ≥ β.
- **6.1** For 0 < δ ≤ T: SH(T,δ) ⇔ ∀y ∈ R_δ: V_T(y) ≤ V_{T−δ}(y), i.e. Λ_δ(T−δ, δ).
- **6.2** For 0 < δ ≤ T ≤ T′: SH(T,δ) ⇒ SH(T′,δ).
- **6.3** For 0 < δ ≤ T and every integer k ≥ 1: SH(T,δ) ⇒ SH(T+(k−1)δ, kδ).
- **6.4** For ROT(ε,a,·) with either cost:
  - (a) SH(T,m) for every integer m ≥ 1 and every T ≥ m;
  - (b) ¬SH(T,δ) whenever 0 < δ ≤ T < T_c and δ ∉ D_ε; in particular ¬SH(T,1/2) for every T ∈ [1/2, T_c);
  - (c) with cost (i) and 0 < δ ≤ T: SH(T,δ) ⇔ (δ ∈ D_ε ∨ T ≥ T_c).
- **6.5** For 0 < δ ≤ T: if V_δ(y) ≤ V_0(y) for every y ∈ R_T, then SH(T,δ).

---

## 8. Worked examples

Each row is a concrete system with its values; every row is proved in `LeanMPCTheorems/Controls.lean`.

| ID | System | Values |
|---|---|---|
| C1.1 | E1 (Theorem 1.5) | (0,N) ∉ 𝒯 for every N; (1,1) ∈ 𝒯; β = (∞, 0, 0, …); S_1 fails, S_2 holds; N_S = 2, N_T = ∞ |
| C1.2 | the example of §9.5 of the paper: V = {0,1,2,3}, E = {(0,0),(1,2),(2,0),(3,1)}, T = {0,1} | R = {0,1,2}, R_2 = {0,2}, X_1 = {0,2,3}, X_2 = {0,1,2}; 𝒯 = ↑(0,2); β = (2,1,0,0,…); N_S = N_T = 2 |
| C1.3 | 2-cycle: V = {0,1}, E = {(0,1),(1,0)}, T = {0} | 𝒯 = ∅; N_S = N_T = ∞ |
| C1.4 | path: V = {0,1,2,3}, E = {(0,1),(1,2),(2,3)}, T = {3} | 𝒯 = ↑(0,4); β = (4,3,2,1,0,…); N_S = N_T = 4 |
| C2.1 | E1 with N = 2 | Rep_1(2) holds; Rep_2(2) fails; W_2(c,(c,z)) = ∅ |
| C3.1 | the system of 3.5 | WTC({0}) holds; CL({0}) fails |
| C3.2 | Example 1 (3.6) | f(−1,0) = −1; f(−1,1/4) = −9/16; f(−9/16,1/4) = −289/65536; f(−289/65536,(17/256)⁴) = 0; X_1 = [−1/2, 1/2] for P[[0,1]] |
| C4.1 | E_R: states x, y_1, y_2, s. The input of x has successors {y_1, y_2} and ℓ = 0; y_1 → y_1 (ℓ = 0), y_2 → s (ℓ = 1), s → s (ℓ = 0). X_f = {y_1, y_2, s}; V_f(y_1) = 5, V_f(y_2) = V_f(s) = 0 | V^r_0 = (∞,5,0,0) and V^r_1 = V^r_2 = (5,5,1,0) on (x, y_1, y_2, s); Σ_1 and RS_1 hold; P_1 fails at y_2 |
| C4.2 | x has one input with successors {y_1, y_2}; y_1 and y_2 have no inputs; X_f = {y_2}; ℓ ≡ 0, V_f ≡ 0 | Σ_1 holds; P_1 fails |
| C5.1 | the counters C_1, C_2, C_3 | N^r_S = 2, 4, 8 |
| C5.2 | the Wielandt systems W_2, W_3, W_4, W_5 | N^r_S = 2, 5, 10, 17 |
| C5.3 | the nominal 2-cycle 0 → 1 → 0 with X_f = {0} | RSF_N fails for every N ≥ 1 |
| C6.1 | ROT with ε = 1/100 and a = 1/2, for each of the two costs | T_c = 25; 1 ∈ D_ε; 1/2 ∉ D_ε; SH(1,1) holds; SH(1,1/2) fails |

Numerical values for 3.6(a): q_1 = 0.25, q_2 = 1/4 + (1/4)^{1/4} ≈ 0.9571067812, q_3 ≈ 1.2390997642, q_4 ≈ 1.3050585677, q_5 ≈ 1.3188272077, and q_∞ ≈ 1.3223501510.
