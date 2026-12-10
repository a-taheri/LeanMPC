# Six theorems on model predictive control — statements and proofs

Areas: horizon conditions · suboptimal (committed-input) MPC · terminal ingredients for nonlinear MPC · robust min-max MPC · verification complexity · continuous-time sampled-data MPC.

The setting is the abstract setting of Section 2 of *LeanMPC: Machine-Checked Model Predictive Control in Lean* ("the paper" below). The statements alone, with the worked examples, are collected in *MPC_Six_Theorems_Statements.md*, with the same numbering; the Lean 4 formalisation is in `LeanMPCTheorems/` (see `README.md` and `docs/THEOREM_INDEX.md`). For every item listed in `docs/THEOREM_INDEX.md`, the proof below follows the construction and the steps of the Lean proof given there.

## Overview

| # | Theorem | Area | Content |
|---|---|---|---|
| 1 | Completeness of the horizon conditions | MPC without terminal ingredients | The conditions "V_{a+1} ≤ V_a on R_b" have no implications beyond the order Ω, and every pattern occurs in a finite system. The shift property and the terminal-condition rung start at independent horizons N_S ≤ N_T; e.g. the shift property can hold from N = 2 although no terminal-condition-type hypothesis on the given terminal set holds at any horizon. |
| 2 | Committed inputs | Suboptimal / real-time MPC | Keeping b−1 inputs of the previous plan and ε-re-optimising the rest gives recursive feasibility and cost descent for every solver **iff** one rung holds. Exact converse. |
| 3 | Only reached terminal states matter | Nonlinear MPC, terminal ingredients | The weak terminal condition is the classical one on X_f ∩ R. When infima are attained, the largest feasible regions of the two coincide. In the paper's Example 1 the classical conditions hold on all of ℝ, and a closed loop can sit at x = −1 forever. |
| 4 | Exact condition for min-max MPC | Robust MPC | Robust recursive feasibility with worst-case descent holds iff, on every successor set, sup V_N ≤ sup V_{N−1}. This is strictly weaker than the pointwise analogue. |
| 5 | Exponential horizons, PSPACE | Robust MPC, verification | There are n-state robust systems in which strong feasibility first holds at horizon 2^{n/2}. Deciding whether it ever holds is PSPACE-complete, versus polynomial time in the nominal case. |
| 6 | The sampling paradox | Continuous-time sampled-data MPC | The exact condition for sampled MPC is given. It propagates to every longer horizon and to multiples of the sampling period, but not to fractions: halving the period can raise the required horizon from 1 to any prescribed size. |

---

## 0. Common setting (the paper's Section 2)

A **problem** is P = (X, U, f, Z, ℓ, V_f, X_f): sets X, U; f : X × U → X; Z ⊆ X × U; ℓ : X × U → ℝ; V_f : X → ℝ; X_f ⊆ X. No topology, compactness or sign condition is assumed.

- **Plans.** For N ∈ ℕ, x ∈ X and u = (u_0,…,u_{N−1}) ∈ U^N: φ_0(x,u) = x and φ_{i+1}(x,u) = f(φ_i(x,u), u_i).
- **Admissible plans.** A_N(x) = { u ∈ U^N : (φ_i(x,u),u_i) ∈ Z for all i < N, and φ_N(x,u) ∈ X_f }.
- **Cost and value.** J_N(x,u) = V_f(φ_N(x,u)) + Σ_{i<N} ℓ(φ_i(x,u),u_i), and V_N(x) = inf_{u∈A_N(x)} J_N(x,u) ∈ [−∞,+∞] with inf ∅ = +∞.
- **Feasible sets.** X_N = { x : A_N(x) ≠ ∅ }.
- **Reach sets.** R_0 = X, R_{b+1} = { f(x,u) : x ∈ R_b, (x,u) ∈ Z }, and R = R_1.

Notions from the paper:
- **Terminal conditions** (4) (x,κ_f(x)) ∈ Z, (5) f(x,κ_f(x)) ∈ X_f, (6) ℓ(x,κ_f(x)) + V_f(f(x,κ_f(x))) ≤ V_f(x).
- **Shift property** S_N (N ≥ 1): ∀x ∀u ∈ A_N(x) ∀δ > 0 ∃v ∈ A_N(f(x,u_0)) with J_N(f(x,u_0),v) ≤ J_N(x,u) − ℓ(x,u_0) + δ.
- **Weak terminal condition (WTC).** For every y ∈ X_f ∩ R and δ > 0 there is v with (y,v) ∈ Z, f(y,v) ∈ X_f and ℓ(y,v) + V_f(f(y,v)) ≤ V_f(y) + δ.
- **Strong feasibility** at N: f(x,u_0) ∈ X_N for all x and u ∈ A_N(x). This is S_N for ℓ ≡ 0, V_f ≡ 0.

A **feasibility-only** problem has ℓ ≡ 0 and V_f ≡ 0. For a finite set V, E ⊆ V × V and T ⊆ V, the **digraph problem** P(V,E,T) is the feasibility-only problem with X = U = V, f(x,u) = u, Z = E and X_f = T. Its plans are walks.

**Lemma 0 (cf. the paper's Lemma 1).**
- (a) *Splitting.* For 0 ≤ k ≤ N: u ∈ A_N(x) iff (φ_i(x,u),u_i) ∈ Z for i < k and (u_k,…,u_{N−1}) ∈ A_{N−k}(φ_k(x,u)). In that case J_N(x,u) = Σ_{i<k} ℓ(φ_i(x,u),u_i) + J_{N−k}(φ_k(x,u),(u_k,…)).
- (b) *Bellman.* V_{N+1}(x) = inf { ℓ(x,u) + V_N(f(x,u)) : (x,u) ∈ Z }.
- (c) *Reach.* R_{b+1} ⊆ R_b, and s ∈ R_b iff some admissible b-step prefix (from some x_0) ends at s.

*Proof.*
- (a) By induction, φ_{k+i}(x,u) = φ_i(φ_k(x,u),(u_k,…)), so constraints and cost split at k.
- (b) By (a) with k = 1. For fixed u the infimum over the tail is ℓ(x,u) + V_N(f(x,u)), because ℓ(x,u) is a real constant; this includes the values ±∞.
- (c) R_1 ⊆ R_0 and the image map is monotone; the characterisation follows by induction. ∎

---

## 1. Theorem 1 — Completeness of the horizon conditions

**Definitions.**
- **Rungs.** For a, b ∈ ℕ, **Λ(a,b): V_{a+1}(s) ≤ V_a(s) for all s ∈ R_b.** Write a rung as (a,N) with N = a+b, and let Ω = { (a,N) ∈ ℕ² : a ≤ N }, ordered componentwise. The **true-rung set** is 𝒯(P) = { (a,N) ∈ Ω : Λ(a,N−a) }. A set U ⊆ Ω is an *up-set* if (a,N) ∈ U and (a,N) ≤ (a′,N′) ∈ Ω imply (a′,N′) ∈ U; ↑(a,N) denotes the principal up-set.
- **Horizon-N weak terminal condition.** For N ∈ ℕ, WTC_N holds if for every y ∈ X_f ∩ R_N and δ > 0 there is v with (y,v) ∈ Z, f(y,v) ∈ X_f and ℓ(y,v) + V_f(f(y,v)) ≤ V_f(y) + δ. WTC_1 is the paper's WTC; WTC_0 is the δ-relaxed, law-free classical condition on all of X_f.
- **Profiles.** β_a(P) = min { b ∈ ℕ : Λ(a,b) } ∈ ℕ ∪ {∞}. A map β : ℕ → ℕ ∪ {∞} is *admissible* if β_a < ∞ ⇒ β_{a+1} ≤ max(β_a − 1, 0) for every a. For U ⊆ Ω let β^U_a = min { N − a : (a,N) ∈ U } (min ∅ = ∞), and for β let U_β = { (a,N) ∈ Ω : N − a ≥ β_a }. We also write ρ_a = β_a − 1 ∈ {−1,0,1,…} ∪ {∞}; in this notation β is admissible iff ρ_a < ∞ ⇒ ρ_{a+1} ≤ max(ρ_a − 1, −1) for every a, and U_β = { (a,N) ∈ Ω : N − a > ρ_a }.
- **Onsets.** N_S = min { N ≥ 1 : S_N } and N_T = min { N ≥ 1 : WTC_N }, with min ∅ = ∞.

**Lemma 1.1 (structure of the ladder).** Let a, b ∈ ℕ.
- (1) Λ(a,b) ⇒ Λ(a,b+1).
- (2) If b ≥ 1, then Λ(a,b) ⇒ Λ(a+1,b−1).
- (3) 𝒯(P) is an up-set.
- (4) For N ≥ 1, (N−1,N) ∈ 𝒯 ⇔ S_N. For N ∈ ℕ, (0,N) ∈ 𝒯 ⇔ WTC_N, and (N,N) ∈ 𝒯 ⇔ V_{N+1} ≤ V_N on X.
- (5) For N ∈ ℕ: if some κ_f satisfies (4)–(6) on X_f ∩ R_N, then WTC_N holds. Conversely, suppose WTC_N holds, some map X → U exists (U ≠ ∅ or X = ∅), and the infimum defining V_1(y) is attained for each y ∈ X_f ∩ R_N; then such a κ_f exists. In particular, if U is finite and nonempty, WTC_N alone implies that such a κ_f exists. The map hypothesis cannot be dropped: if X ≠ ∅ = U, then X_f ∩ R_N = ∅ (for N ≥ 1, and for N = 0 once WTC_0 holds), so the other hypotheses hold vacuously, yet no κ_f exists.

*Proof.*
- (1) R_{b+1} ⊆ R_b by Lemma 0(c).
- (2) Let s ∈ R_{b−1} and (s,u) ∈ Z. Then f(s,u) ∈ R_b, so ℓ(s,u) + V_{a+1}(f(s,u)) ≤ ℓ(s,u) + V_a(f(s,u)). Take the infimum over u and use Lemma 0(b).
- (3) Let (a,N) ∈ 𝒯 and (a,N) ≤ (a′,N′) ∈ Ω. Since (N′ − a′) + (a′ − a) = N′ − a ≥ N − a, (1) turns Λ(a,N−a) into Λ(a, (N′−a′) + (a′−a)), and a′ − a applications of (2) give Λ(a′, N′−a′).
- (4) *First claim.* (N−1,N) ∈ 𝒯 is Λ(N−1,1).
  - (⇒) Let u ∈ A_N(x), δ > 0 and y = f(x,u_0) ∈ R_1. The tail t = (u_1,…,u_{N−1}) lies in A_{N−1}(y), so V_N(y) ≤ V_{N−1}(y) ≤ J_{N−1}(y,t) < J_{N−1}(y,t) + δ. Hence some v ∈ A_N(y) has J_N(y,v) < J_{N−1}(y,t) + δ = J_N(x,u) − ℓ(x,u_0) + δ.
  - (⇐) Let s = f(x,a) ∈ R_1 with (x,a) ∈ Z, and w ∈ A_{N−1}(s). The plan (a,w) lies in A_N(x), so for every δ > 0, S_N gives v ∈ A_N(s) with J_N(s,v) ≤ J_N(x,(a,w)) − ℓ(x,a) + δ = J_{N−1}(s,w) + δ. Hence V_N(s) ≤ J_{N−1}(s,w) for every w, i.e. V_N(s) ≤ V_{N−1}(s).

  *Second claim.* V_0 = V_f on X_f and +∞ elsewhere, and V_1(y) = inf { ℓ(y,v) + V_f(f(y,v)) : (y,v) ∈ Z, f(y,v) ∈ X_f }. For y ∈ R_N ∖ X_f the inequality V_1(y) ≤ V_0(y) = +∞ is trivial; for y ∈ X_f ∩ R_N, V_1(y) ≤ V_f(y) is exactly WTC_N at y. *Third claim.* R_0 = X.
- (5) A terminal law witnesses WTC_N for every δ. Conversely, fix any map κ_0 : X → U. For y ∈ X_f ∩ R_N, WTC_N gives inf { ℓ(y,v) + V_f(f(y,v)) : (y,v) ∈ Z, f(y,v) ∈ X_f } ≤ V_f(y), and the infimum is attained by some v_y. Put κ_f(y) = v_y for y ∈ X_f ∩ R_N and κ_f = κ_0 elsewhere; then (4)–(6) hold on X_f ∩ R_N. If U is finite and nonempty, a constant map serves as κ_0; for y ∈ X_f ∩ R_N, WTC_N (with δ = 1) makes the set nonempty, and a nonempty finite set of reals contains its infimum. ∎

**Theorem 1.**
1. *(Shape.)*
   - (i) For every problem P, β(P) is admissible and 𝒯(P) = U_{β(P)}; that is, 𝒯(P) = { (a,N) ∈ Ω : N − a > ρ_a(P) }.
   - (ii) For every up-set U, β^U is admissible and U_{β^U} = U.
   - (iii) For every admissible β, U_β is an up-set and β^{U_β} = β.

   So U ↦ β^U is a bijection from the up-sets of Ω onto the admissible profiles, with inverse β ↦ U_β.
2. *(Realisation.)* For every up-set U ⊆ Ω, including ∅ and Ω, there is a finite digraph problem P with 𝒯(P) = U.
3. *(No further implications.)* For (a,N), (a′,N′) ∈ Ω the following are equivalent: (i) (a,N) ≤ (a′,N′); (ii) for every problem, (a,N) ∈ 𝒯 ⇒ (a′,N′) ∈ 𝒯; (iii) the same for every finite digraph problem.
4. *(Onsets.)*
   - (i) N_S ≤ N_T, and N_S = 1 ⇔ N_T = 1.
   - (ii) For N ≥ 1: S_N ⇔ N ≥ N_S, and WTC_N ⇔ N ≥ N_T.
   - (iii) Every pair 1 ≤ p ≤ q ≤ ∞ with (p = 1 ⇒ q = 1) is (N_S, N_T) of some finite digraph problem.
   - (iv) For finite digraph problems and N ∈ ℕ, WTC_N holds iff some terminal law satisfies (4)–(6) on X_f ∩ R_N, the hypothesis of the paper's Theorem 1. So N_T is also the least horizon N ≥ 1 at which such a terminal law exists.
5. *(Two states suffice; one does not.)* Let E1 = P({c,z}, {(c,c),(c,z),(z,c)}, {z}).
   - (i) 𝒯(E1) = { (a,N) ∈ Ω : a ≥ 1 }, N_S = 2 and N_T = ∞.
   - (ii) For every N ≥ 1, z ∈ X_f ∩ R_N, and no κ_f satisfies both (4) and (5) at z.
   - (iii) X_1 = {c} and X_N = {c,z} for every N ≥ 2, and the plan (z) ∈ A_1(c) leads out of X_1, so horizon 1 is not recursively feasible.
   - (iv) Every problem with one state has N_S ∈ {1,∞}.

*Proof of 1.* By Lemma 1.1(1), Λ(a,b) ⇔ b ≥ β_a(P). Admissibility iterates: if β is admissible and β_a ≤ n, then β_{a+k} ≤ max(n − k, 0) for every k ≥ 0, by induction on k.
- (i) If β_a(P) = n < ∞, then Λ(a,n). For n ≥ 1, Lemma 1.1(2) gives Λ(a+1, n−1); for n = 0, Lemma 1.1(1) and (2) give Λ(a,1) and then Λ(a+1,0). In both cases β_{a+1}(P) ≤ max(n − 1, 0), so β(P) is admissible. Moreover (a,N) ∈ 𝒯(P) ⇔ Λ(a, N−a) ⇔ β_a(P) ≤ N − a, i.e. 𝒯(P) = U_{β(P)}.
- (ii) Let U be an up-set and β = β^U. If β_a = n < ∞, some (a,N) ∈ U has N − a ≤ n. If a + 1 ≤ N, then (a+1,N) ∈ U and β_{a+1} ≤ N − a − 1 ≤ n − 1; otherwise N = a, (a+1,a+1) ∈ U and β_{a+1} = 0. So β is admissible. If (a,N) ∈ Ω and β_a ≤ N − a, some (a,N′) ∈ U has N′ − a ≤ N − a, and (a,N) ∈ U because (a,N′) ≤ (a,N). Conversely, (a,N) ∈ U gives β_a ≤ N − a. So U_{β^U} = U.
- (iii) Let β be admissible, (a,N) ∈ U_β and (a,N) ≤ (a′,N′) ∈ Ω. Then β_a ≤ N − a, so β_{a′} ≤ max(N − a′, 0) ≤ N′ − a′, and (a′,N′) ∈ U_β. If β_a = ∞, no (a,N) lies in U_β and β^{U_β}_a = ∞. If β_a = n < ∞, then (a, a+n) ∈ U_β, and every (a,N) ∈ U_β has N − a ≥ β_a; so β^{U_β}_a = β_a. ∎

*Digraph problems.* The proof of 2 uses four facts.
- (D1) Every admissible plan of a digraph problem costs 0, so V_N = 0 on X_N and +∞ elsewhere. Hence Λ(a,b) holds iff every s ∈ R_b ∩ X_a lies in X_{a+1}.
- (D2) A vertex with a self-loop lies in every R_b, and if it lies in X_a it lies in X_{a+1}. A vertex of T with a self-loop lies in every X_a.
- (D3) In a disjoint union of digraph problems, X_a and R_b are the unions of those of the components. By (D1), Λ(a,b) holds for the union iff it holds for every component.
- (D4) The 2-cycle 0 → 1 → 0 with T = {0} has X_a = {a mod 2} and R_b = {0,1}. By (D1) no rung holds.

*Path gadget.* For integers 0 ≤ x ≤ M and a flag inf ∈ {true, false}, the digraph G(x,M,inf) has the vertices v_0,…,v_M, w and r; the edges v_d → v_{d−1} (1 ≤ d ≤ M), v_d → w (x < d ≤ M), w → w, r → r, and r → v_M if inf; and T = {v_0, w}.
- v_d ∈ X_a ⇔ a = d or (x < d and a ≥ 1). A walk from v_d descends along the path; the walk that reaches v_0 has length d and stops there, since v_0 has no out-edge. If d > x, the walks v_d → w → w → ⋯ have every length a ≥ 1. If d ≤ x, no vertex v_e with e ≤ d has an edge to w.
- v_d ∈ R_b ⇔ b = 0 or d + b ≤ M or inf. A walk of length b that ends at v_d descends from v_{d+b}, or, if inf, starts at r and loops there first.
- w and r have self-loops. By (D1) and (D2), Λ(a,b) fails iff some v_d ∈ R_b lies in X_a ∖ X_{a+1}, i.e. iff d = a ≤ x and v_a ∈ R_b. Hence **Λ(a,b) ⇔ ¬(a ≤ x ∧ (inf ∨ a + b ≤ M))**.

*Proof of 2.* Let β be admissible. If β ≡ ∞, the 2-cycle (D4) has Λ(a,b) ⇔ β_a ≤ b. Otherwise some β_{a_0} = n is finite, and β_{a_0+n} = 0 by iterated admissibility. Let K be the least a with β_a = 0; then β_a = 0 for a ≥ K and β_i ≥ 1 for i < K. Let H be the disjoint union, over i < K, of the gadgets G(i, M_i, [β_i = ∞]), with M_i = i + β_i − 1 if β_i < ∞ and M_i = i otherwise (for K = 0, H is empty and every rung holds). By (D3) and the gadget formula, Λ(a,b) holds in H iff no i < K satisfies a ≤ i and (β_i = ∞ or a + b ≤ i + β_i − 1).
- If b < β_a, then a < K, and i = a satisfies the condition, since b ≤ β_a − 1. So Λ(a,b) fails.
- If β_a ≤ b and a ≤ i < K, iterated admissibility gives β_i ≤ max(b − (i − a), 0), and β_i ≥ 1. So β_i < ∞ and i + β_i − 1 ≤ a + b − 1 < a + b, and i does not satisfy the condition. So Λ(a,b) holds.

Hence Λ(a,b) ⇔ β_a ≤ b in H, so β(H) = β and 𝒯(H) = U_β by 1(i). Given an up-set U, apply this to β = β^U, which is admissible with U_{β^U} = U by 1(ii): then 𝒯(H) = U. ∎

*Proof of 3.* (i)⇒(ii) is Lemma 1.1(3), and (ii)⇒(iii) is trivial. For (iii)⇒(i), realise ↑(a,N) by 2: then (a,N) ∈ 𝒯 = ↑(a,N), so (a′,N′) ∈ ↑(a,N). ∎

*Proof of 4.*
- (i), (ii). If 1 ≤ M ≤ N, then (M−1,M) ≤ (N−1,N) and (0,M) ≤ (0,N), so S_M ⇒ S_N and WTC_M ⇒ WTC_N (Lemma 1.1(3), (4)); this gives (ii). Since (0,N) ≤ (N−1,N), WTC_N ⇒ S_N, so N_S ≤ N_T. Also S_1 ⇔ (0,1) ∈ 𝒯 ⇔ WTC_1, so N_S = 1 ⇔ N_T = 1.
- (iii). The set S = { (a,N) ∈ Ω : (p ≤ a+1 and p ≤ N) or q ≤ N } is an up-set. Realise it by 2. For N ≥ 1: S_N ⇔ (N−1,N) ∈ S ⇔ p ≤ N, using p ≤ q; and WTC_N ⇔ (0,N) ∈ S ⇔ q ≤ N, because p ≤ 1 forces p = 1 and then q = 1 ≤ N. Hence N_S = p and N_T = q.
- (iv). In a finite digraph problem U = X is finite and the identity is a map X → U, so Lemma 1.1(5) applies. ∎

*Proof of 5.*
- In E1, X_0 = {z}, X_1 = {c} (c is the only vertex with an edge into z), and X_N = {c,z} for N ≥ 2 (both vertices have an edge into c, and {c,z} is then stable). Every vertex has an in-edge, so R_b = {c,z} for every b.
- By (D1), Λ(0,b) fails (z ∈ R_b ∩ X_0, z ∉ X_1), and Λ(a,b) holds for a ≥ 1 (X_{a+1} = {c,z}). So 𝒯(E1) = { (a,N) ∈ Ω : a ≥ 1 }; S_N ⇔ (N−1,N) ∈ 𝒯 ⇔ N ≥ 2, and WTC_N ⇔ (0,N) ∈ 𝒯 never holds. So N_S = 2 and N_T = ∞.
- (ii) z ∈ X_f ∩ R_N, and (4)–(5) at z need an edge from z into X_f = {z}; the only edge out of z goes to c.
- (iii) (c,z) ∈ E and z ∈ T, so (z) ∈ A_1(c); the sets X_N were computed above.
- (iv) Let X = {x₀}. If S_1 holds, N_S = 1. Otherwise Λ(0,1) fails: x₀ ∈ R_1, so some (x₀,u₀) ∈ Z, and V_1(x₀) > V_0(x₀). Then x₀ ∈ X_f, V_0(x₀) = V_f(x₀), and V_1(x₀) ≤ ℓ(x₀,u₀) + V_f(x₀) is real; put c = V_1(x₀) − V_f(x₀) > 0. Every (x₀,u) ∈ Z has ℓ(x₀,u) ≥ c, because V_1(x₀) ≤ ℓ(x₀,u) + V_f(x₀). By Lemma 0(b), c + V_a(x₀) ≤ V_{a+1}(x₀) ≤ ℓ(x₀,u₀) + V_a(x₀), so every V_a(x₀) is real and V_{a+1}(x₀) > V_a(x₀). Hence Λ(a,1) fails for every a, i.e. S_N fails for every N ≥ 1 (Lemma 1.1(4)), and N_S = ∞. ∎

---

## 2. Theorem 2 — MPC with committed inputs (suboptimal MPC)

**Definitions** (a ∈ ℕ, b ≥ 1, N = a+b).
- **Replacement property** Rep_b(N): ∀x ∀u ∈ A_N(x) ∀δ > 0 ∃v ∈ A_N(f(x,u_0)) with v_i = u_{i+1} for 0 ≤ i ≤ b−2 and J_N(f(x,u_0),v) ≤ J_N(x,u) − ℓ(x,u_0) + δ.
- **Warm class.** W_b(x,p) = { q ∈ A_N(f(x,p_0)) : q_i = p_{i+1}, 0 ≤ i ≤ b−2 }, and B_b(x,p) = inf_{q ∈ W_b(x,p)} J_N(f(x,p_0),q).
- **b-warm ε-sequence**, for a sequence (ε_k) of strictly positive reals: p_0 ∈ A_N(x_0), and for every k: x_{k+1} = f(x_k,p_{k,0}), p_{k+1} ∈ W_b(x_k,p_k), J_N(x_{k+1},p_{k+1}) ≤ B_b(x_k,p_k) + ε_k.
- *Interpretation:* the b−1 inputs after the applied one are committed (for example by computation delay); only the last a+1 inputs are re-optimised.

**Theorem 2.**
1. Λ(a,b) ⇔ Rep_b(N).
2. If Λ(a,b) holds, every b-warm ε-sequence satisfies p_k ∈ A_N(x_k) and J_N(x_{k+1},p_{k+1}) ≤ J_N(x_k,p_k) − ℓ(x_k,p_{k,0}) + ε_k. Consequently Σ_{k<K} ℓ ≤ J_0 − J_K + Σ_{k<K} ε_k. If moreover ℓ, V_f ≥ 0 and Σε_k < ∞, then Σ_k ℓ < ∞, ℓ_k → 0, and σ(x_k) → 0 for every σ : X → ℝ_{≥0} with σ ≤ ℓ on Z.
3. If Λ(a,b) holds and V_{a+1} > −∞ on R_b (automatic if ℓ, V_f ≥ 0 or U is finite), then b-warm ε-sequences exist from every x_0 ∈ X_N and p_0 ∈ A_N(x_0).
4. If Λ(a,b) fails, there are x ∈ X_N, p ∈ A_N(x) and η > 0 such that either W_b(x,p) = ∅, or every q ∈ W_b(x,p) has J_N(f(x,p_0),q) ≥ J_N(x,p) − ℓ(x,p_0) + η.
5. For 1 ≤ b′ ≤ b ≤ N: W_b ⊆ W_{b′}, B_{b′} ≤ B_b, and Λ(N−b,b) ⇒ Λ(N−b′,b′).
6. Rep_1(N) = S_N, and Rep_N(N) ⇔ WTC_N.

*Proof.* A plan u ∈ U^N is split as u = (p,q), with p = (u_0,…,u_{b−1}) and q = (u_b,…,u_{N−1}).

**Decomposition.** Let u ∈ A_N(x), s = φ_b(x,u) and y = f(x,u_0). By Lemma 0(a), p is an admissible prefix from x to s ∈ R_b, and q ∈ A_a(s). The plans of W_b(x,u) are exactly the plans (u_1,…,u_{b−1},w) with w ∈ A_{a+1}(s) (Lemma 0(a) at y), and such a plan costs C + J_{a+1}(s,w), where C = Σ_{i=1}^{b−1} ℓ(φ_i(x,u),u_i). Hence
- B_b(x,u) = C + V_{a+1}(s), and J_N(x,u) − ℓ(x,u_0) = C + J_a(s,q).

Since δ > 0 in Rep_b(N) is arbitrary, Rep_b(N) holds iff B_b(x,u) ≤ J_N(x,u) − ℓ(x,u_0) for all x and u ∈ A_N(x), i.e. iff **V_{a+1}(s) ≤ J_a(s,q)** for every such split.

**1.** By Lemma 0(c), every s ∈ R_b is the end of an admissible prefix p from some x, and then (p,q) ∈ A_N(x) for every q ∈ A_a(s). So the condition above says V_{a+1}(s) ≤ J_a(s,q) for all s ∈ R_b and q ∈ A_a(s), i.e. V_{a+1}(s) ≤ V_a(s) on R_b, which is Λ(a,b).

**2.** By 1, B_b(x_k,p_k) ≤ J_N(x_k,p_k) − ℓ(x_k,p_{k,0}) whenever p_k ∈ A_N(x_k). Since p_{k+1} ∈ W_b(x_k,p_k) ⊆ A_N(x_{k+1}), induction gives p_k ∈ A_N(x_k) for every k, and J_N(x_{k+1},p_{k+1}) ≤ B_b(x_k,p_k) + ε_k gives the descent; summing it over k < K gives the bound. If ℓ, V_f ≥ 0, then J_N ≥ 0, so the partial sums of the series Σ_k ℓ(x_k,p_{k,0}) of non-negative terms are bounded by J_N(x_0,p_0) + Σ_k ε_k. Hence the series converges, its terms tend to 0, and 0 ≤ σ(x_k) ≤ ℓ(x_k,p_{k,0}) → 0.

**3.** Let u ∈ A_N(x). Then V_{a+1}(s) ≤ V_a(s) ≤ J_a(s,q) < ∞ by Λ(a,b), and V_{a+1}(s) > −∞ by hypothesis, so B_b(x,u) = C + V_{a+1}(s) is real, and for every e > 0 some v ∈ W_b(x,u) has J_N(f(x,u_0),v) ≤ B_b(x,u) + e. Choosing such a v with e = ε_k at step k defines the sequence recursively. If ℓ, V_f ≥ 0, every cost is ≥ 0, so V_{a+1} ≥ 0. If U is finite, A_{a+1}(s) is finite, so V_{a+1}(s) is +∞ or the minimum of finitely many reals.

**4.** If Λ(a,b) fails, some s ∈ R_b has V_a(s) < V_{a+1}(s). Write s = φ_b(x,p) with an admissible prefix p (Lemma 0(c)), choose q ∈ A_a(s) with J_a(s,q) < V_{a+1}(s), and put u = (p,q) ∈ A_N(x).
- If V_{a+1}(s) = ∞, then A_{a+1}(s) = ∅, so W_b(x,u) = ∅.
- Otherwise put η = V_{a+1}(s) − J_a(s,q) > 0. Every plan of W_b(x,u) costs C + J_{a+1}(s,w) ≥ C + V_{a+1}(s) = C + J_a(s,q) + η = J_N(x,u) − ℓ(x,u_0) + η.

**5.** W_b imposes more equalities than W_{b′}, so W_b ⊆ W_{b′} and B_{b′} ≤ B_b. For the last claim, apply Lemma 1.1(2) b − b′ times to Λ(N−b, b) = Λ(N−b, b′ + (b−b′)).

**6.** For b = 1 the equalities are void, so Rep_1(N) is S_N. For b = N (a = 0), 1 gives Rep_N(N) ⇔ Λ(0,N), which is WTC_N by Lemma 1.1(4). ∎

*Example (sharp in b).* In E1 with N = 2, b = 1 works because S_2 holds. For b = 2, from c with p = (c,z): W_2(c,p) = { q ∈ A_2(c) : q_0 = z } = ∅.

---

## 3. Theorem 3 — Only reached terminal states matter (nonlinear MPC and terminal ingredients)

**Setting.**
- Fix ℓ and V_f, and write P[S] for P with terminal set S ⊆ X.
- For y ∈ X let Γ_S(y) = { ℓ(y,v) + V_f(f(y,v)) : (y,v) ∈ Z, f(y,v) ∈ S }.
- **WTC(S):** inf Γ_S(y) ≤ V_f(y) for every y ∈ S ∩ R. This is the paper's weak terminal condition with terminal set S.
- **CL(S):** for every y ∈ S some v satisfies (y,v) ∈ Z, f(y,v) ∈ S and ℓ(y,v) + V_f(f(y,v)) ≤ V_f(y); that is, Γ_S(y) ∩ (−∞, V_f(y)] ≠ ∅ for every y ∈ S. If some map κ_0 : X → U exists (U ≠ ∅ or X = ∅), this is equivalent to: some κ_f satisfies (4)–(6) at every x ∈ S (take a witness v_y as κ_f(y) for y ∈ S, and κ_0 elsewhere). Without such a map the equivalence fails for S = ∅.

**Theorem 3.** Let P be a problem.
1. *(Only reached terminal states matter.)* For every S ⊆ X and N ≥ 1, P[S] and P[S ∩ R_N] have the same admissible plans, costs and values at horizon N. In particular, P[S] and P[S ∩ R] define the same MPC problem at every horizon N ≥ 1.
2. *(Weak = classical on reached terminal states.)* CL(S) ⇒ WTC(S), and WTC(S) ⇔ WTC(S ∩ R). If inf Γ_S(y) is attained for every y ∈ S ∩ R with Γ_S(y) ≠ ∅ (in particular if U is finite), then WTC(S) ⇔ CL(S ∩ R).
3. *(Largest terminal sets.)* 𝒲 = { S : WTC(S) } and 𝒞 = { S : CL(S) } are closed under arbitrary unions. So W* = ⋃𝒲 ∈ 𝒲 and C* = ⋃𝒞 ∈ 𝒞, and C* ⊆ W*. For S ∈ 𝒲 and N ≥ 1: X_N(P[S]) ⊆ X_N(P[W*]) and V_N(P[S]) ≥ V_N(P[W*]). The same holds for 𝒞 and C*.
4. *(No gain under attainment.)* Suppose inf Γ_{W*}(y) is attained for every y ∈ W* ∩ R. Then W* ∩ R = C* ∩ R, and P[W*] and P[C*] define the same MPC problem at every horizon N ≥ 1. Hence, at no horizon does a terminal set satisfying the weak condition give a larger feasible set or a smaller optimal value than the largest classical terminal set with the same ℓ and V_f.
5. *(Without attainment the gap is real.)* Take X = {0}, U = ℝ, f ≡ 0, Z = { (0,u) : u > 0 }, ℓ(0,u) = u and V_f = 0. Then W* = {0} and C* = ∅, so X_N(P[W*]) = {0} while X_N(P[C*]) = ∅ for every N ≥ 1.
6. *(The paper's Example 1.)* Let X = U = ℝ, Z = { (x,u) : 0 ≤ u ≤ 1/4 }, x⁺ = f(x,u) = −(x² − u)², ℓ = u² and V_f = 0 (the input bound 0 ≤ u ≤ 1/4 is part of Z).
   - (a) R = (−∞,0], so for X_f = [0,1], X_f ∩ R = {0}; P[[0,1]] and P[{0}] coincide for N ≥ 1. Moreover X_N = [−√q_N, √q_N] with q_1 = 1/4 and q_{N+1} = 1/4 + q_N^{1/4}. The sequence (q_N) increases strictly to the unique positive root q_∞ ≈ 1.322350 of q = 1/4 + q^{1/4}, so ⋃_N X_N = (−√q_∞, √q_∞), an open interval.
   - (b) C* = W* = ℝ: with κ_f ≡ 0 the classical conditions hold on the whole state space. P[ℝ] has X_N = ℝ and V_N ≡ 0 for all N ≥ 1, and its unique optimal plan is u ≡ 0.
   - (c) For P[[0,1]] with κ_f ≡ 0 and every N ≥ 4: the states x_k ≡ −1, with the solver returning at every step the plan (0,…,0, 1/4, 1/4, (17/256)⁴) (N−3 zeros), form a closed-loop sequence in the sense of the paper's Definition 1, with (R2) holding with equality and ℓ(x_k, u_k(0)) = 0 for every k.

*Proof.*

**1.** For N ≥ 1, the terminal state of u ∈ A_N(x) lies in R_N ⊆ R by Lemma 0(c). So φ_N ∈ S ⇔ φ_N ∈ S ∩ R_N. The transition constraints and the cost do not involve the terminal set.

**2.**
- A terminal law witnesses WTC at every point of S ⊇ S ∩ R.
- For y ∈ S ∩ R and admissible (y,v), f(y,v) ∈ R, so f(y,v) ∈ S ⇔ f(y,v) ∈ S ∩ R. Hence Γ_S(y) = Γ_{S∩R}(y), which gives WTC(S) ⇔ WTC(S ∩ R).
- Assume WTC(S). For y ∈ S ∩ R, inf Γ_S(y) ≤ V_f(y) < ∞, so Γ_S(y) ≠ ∅ and the infimum is attained. A minimiser v_y has value ≤ V_f(y) and f(y,v_y) ∈ S ∩ R. So v_y witnesses CL(S ∩ R) at y. Conversely, CL(S ∩ R) ⇒ WTC(S ∩ R) ⇔ WTC(S).

**3.**
- *Unions.* Let S = ⋃_i S_i. If y ∈ S_i, then Γ_{S_i}(y) ⊆ Γ_S(y). So the inequality for S_i at y gives the one for S, and a witness for S_i is a witness for S. Hence both families are closed under unions.
- *Inclusion.* C* ∈ 𝒞 ⊆ 𝒲 by item 2, so C* ⊆ W*.
- *Monotonicity.* A larger terminal set admits more plans, so X_N grows and V_N decreases.

**4.** By item 2 with S = W*, CL(W* ∩ R) holds, so W* ∩ R ⊆ C* ∩ R. Also C* ⊆ W*. By item 1, P[W*] ≡ P[W* ∩ R] = P[C* ∩ R] ≡ P[C*] for N ≥ 1.

**5.** Γ_{{0}}(0) = (0,∞), with infimum 0 = V_f(0) not attained. So WTC({0}) holds and CL({0}) fails, since it would need u ≤ 0 < u. Hence 𝒞 = {∅}. With X_f = {0} every positive input sequence is admissible.

**6(a).**
- f ≤ 0, and y = f((−y)^{1/4}, 0) for y ≤ 0, so R = (−∞,0]. Apply item 1.
- By induction, x ∈ X_N ⇔ x² ≤ q_N for N ≥ 1. For N = 1, f(x,u) ∈ [0,1] forces f(x,u) = 0, i.e. u = x², which is admissible iff x² ≤ 1/4. For the step, f(x,u)² ≤ q_N ⇔ |x² − u| ≤ q_N^{1/4}, and some u ∈ [0,1/4] satisfies this iff x² ≤ 1/4 + q_N^{1/4} = q_{N+1} (take u = x² if x² ≤ 1/4, and u = 1/4 otherwise).
- With q_0 := 0, the map g(q) = 1/4 + q^{1/4} is strictly increasing and q_0 < q_1, so (q_N) is strictly increasing. It is bounded by 2: q ≤ 2 gives q^{1/4} ≤ 3/2 and g(q) ≤ 7/4. Let q_∞ = sup_N q_N. Then q_N → q_∞, q_N < q_{N+1} ≤ q_∞, and q_∞ = g(q_∞) by continuity of g.
- *Uniqueness.* If r > 0 and r = g(r), then s = r^{1/4} satisfies s⁴ = s + 1/4 and s³ > 1, since s³ ≤ 1 would give s⁴ ≤ s. For two such values s and t, 0 = (s⁴ − s) − (t⁴ − t) = (s − t)(s³ + s²t + st² + t³ − 1), and the second factor is > 0. So s = t, and r = s⁴ = q_∞.
- If x ∈ X_N, then x² ≤ q_N < q_∞. If x² < q_∞ = sup_N q_N, then x² < q_n ≤ q_{n+1} for some n, so x ∈ X_{n+1}. Hence ⋃_{N≥1} X_N = (−√q_∞, √q_∞).

**6(b).**
- (y,0) ∈ Z, f(y,0) = −y⁴ ∈ ℝ, and ℓ(y,0) + V_f = 0 ≤ V_f(y). So CL(ℝ) holds.
- Without a terminal constraint every plan with inputs in [0,1/4] is admissible, and Σu_i² ≥ 0 with equality only for u ≡ 0.

**6(c).**
- −1 → −9/16 → −(17/256)² → 0 under the inputs 1/4, 1/4, (17/256)⁴, all in [0,1/4]. Also f(−1,0) = −1, so the leading zeros keep the state at −1.
- The shifted sequence (0,…,0, 1/4, 1/4, (17/256)⁴, κ_f(0) = 0) is admissible at x_{k+1} = −1 and has the same cost as u_k. Returning u_{k+1} = u_k therefore satisfies (R2) with equality.
- ℓ(−1, 0) = 0. ∎

**Reading.**
- Under attainment, which holds for continuous f, compact U, closed X_f and continuous costs, and for finite U, the weak terminal condition has exactly the reach of the classical conditions applied to X_f ∩ R. Its additional generality is the non-attained case (item 5, which is the paper's own scalar counterexample).
- In Example 1 the stage cost does not penalise the state, so the classical conditions hold everywhere. MPC guarantees in Example 1 imply neither convergence nor stability:
  - in 6(b), the optimal plan u ≡ 0 gives the closed loop x⁺ = −x⁴, so |x_k| = |x_0|^{4^k}, which diverges from every |x_0| > 1;
  - in 6(c), the guarantees (a)–(d) of the paper's Theorem 1 hold, yet x_k ↛ 0. The only σ admissible in its item (d) is σ ≡ 0, because σ(x) ≤ ℓ(x,0) = 0.
- With ℓ = x² + u² instead, C* = {0} and W* = [0,∞), and again P[W*] ≡ P[C*] (item 4).

---

## 4. Theorem 4 — Exact condition for robust (min-max) MPC

**Setting.** A robust problem P^r = (X, U, f, Z, W, ℓ, V_f, X_f).
- W assigns to each (x,u) ∈ Z a non-empty set W(x,u), and f : (x,u,w) ↦ X.
- Successor set Succ(x,u) = { f(x,u,w) : w ∈ W(x,u) }; robust reach set R^r = ⋃_{(x,u)∈Z} Succ(x,u).
- **Feedback policies.** Π_0(x) = {∅} if x ∈ X_f and ∅ otherwise. π ∈ Π_{N+1}(x) is a pair (u,σ) with (x,u) ∈ Z and σ(w) ∈ Π_N(f(x,u,w)) for every w ∈ W(x,u).
- **Worst-case cost.** J_0(x,∅) = V_f(x), and J_{N+1}(x,(u,σ)) = ℓ(x,u) + sup_w J_N(f(x,u,w),σ(w)). Every policy has J_N(x,π) ∈ (−∞,+∞], by induction on N: V_f is real, and since W(x,u) ≠ ∅ the supremum is at least J_N(f(x,u,w₀),σ(w₀)) > −∞ for some w₀. V^r_N(x) = inf_{π∈Π_N(x)} J_N(x,π), and X^r_N = { x : Π_N(x) ≠ ∅ }.
- **Robust shift property RS_N** (N ≥ 1): for all x, all π = (u,σ) ∈ Π_N(x) with J_N(x,π) < ∞, all w ∈ W(x,u) and all δ > 0, there is π′ ∈ Π_N(y), y = f(x,u,w), with J_N(y,π′) ≤ J_N(x,π) − ℓ(x,u) + δ.
- **Σ_N:** for every (x,u) ∈ Z, sup_{y∈Succ(x,u)} V^r_N(y) ≤ sup_{y∈Succ(x,u)} V^r_{N−1}(y).
- **P_N (pointwise):** V^r_N ≤ V^r_{N−1} on R^r.

**Lemma 4.0 (robust Bellman).** V^r_{N+1}(x) = inf_{(x,u)∈Z} [ ℓ(x,u) + sup_{y∈Succ(x,u)} V^r_N(y) ].

*Proof.*
- (≥) J(x,(u,σ)) ≥ ℓ + sup_w V^r_N(y_w).
- (≤) Fix u with c := sup_w V^r_N(y_w) < ∞. For each real θ > c and each w, choose σ(w) with J_N(y_w,σ(w)) < θ. Then J ≤ ℓ + θ for every θ > c. ∎

**Theorem 4.**
1. **RS_N ⇔ Σ_N.**
2. P_N ⇒ Σ_N. In the nominal case (all successor sets singletons) Σ_N ⇔ P_N, and RS_N is the paper's shift property. In general Σ_N ⇏ P_N, already for finite feasibility-only problems and for finite problems with finite costs.
3. Σ_N ⇒ [V^r_{N+1} ≤ V^r_N on X] ⇒ Σ_{N+1}; hence RS_N ⇒ RS_{N+1}.
4. *(Closed loop.)* Let N ≥ 1, let ω be a disturbance rule (ω_k(x,u) ∈ W(x,u) for (x,u) ∈ Z and k ∈ ℕ) and (ε_k) positive reals; u_k denotes the first input of π_k.
   - If RS_N holds, then for every x_0 and π_0 ∈ Π_N(x_0) with J_N(x_0,π_0) < ∞ there are π_k ∈ Π_N(x_k), starting at π_0, with x_{k+1} = f(x_k,u_k,w_k), w_k = ω_k(x_k,u_k), and J_N(x_{k+1},π_{k+1}) ≤ J_N(x_k,π_k) − ℓ(x_k,u_k) + ε_k.
   - Every sequence π_k ∈ Π_N(x_k) with J_N(x_0,π_0) < ∞, x_{k+1} = f(x_k,u_k,w_k) for some w_k ∈ W(x_k,u_k), and the inequality above satisfies x_k ∈ X^r_N, (x_k,u_k) ∈ Z and Σ_{k<K} ℓ ≤ J_0 − J_K + Σ_{k<K} ε_k; this part does not assume RS_N. If ℓ, V_f ≥ 0 and Σε_k < ∞, then Σℓ < ∞ and σ(x_k) → 0 for every σ with 0 ≤ σ ≤ ℓ on Z.
   - If RS_N fails, then for some x_0, some π_0 ∈ Π_N(x_0) with finite cost, some w_0 and some ε_0 > 0, no admissible π_1 meets the inequality.
5. *(Feasibility-only.)* If ℓ ≡ 0 and V_f ≡ 0, Σ_N is **robust strong feasibility** RSF_N: for every (x,u) ∈ Z, Succ(x,u) ⊆ X^r_{N−1} ⇒ Succ(x,u) ⊆ X^r_N.

*Proof.*

**1 (⇐).** Let π = (u,σ) with J := J_N(x,π) < ∞.
- J − ℓ(x,u) = sup_{w′} J_{N−1}(y_{w′},σ(w′)) ≥ sup_{w′} V_{N−1}(y_{w′}) ≥ sup_{w′} V_N(y_{w′}) ≥ V_N(y_w), using Σ_N.
- So V_N(y_w) < ∞, and some π′ ∈ Π_N(y_w) has J_N(y_w,π′) ≤ J − ℓ + δ. This covers both V_N(y_w) finite and V_N(y_w) = −∞.

**1 (⇒).** Fix (x,u) ∈ Z and w₀ ∈ W(x,u), let S = sup_w V_{N−1}(y_w), and let r > S be real. Choose tails σ(w) ∈ Π_{N−1}(y_w) with J_{N−1}(y_w,σ(w)) < r. Then π = (u,σ) has J_N(x,π) ≤ ℓ(x,u) + r < ∞, and RS_N gives, for every δ > 0, some π′ ∈ Π_N(y_{w₀}) with J_N(y_{w₀},π′) ≤ J_N(x,π) − ℓ(x,u) + δ ≤ r + δ. Hence V_N(y_{w₀}) ≤ r for every real r > S, so V_N(y_{w₀}) ≤ S. Taking the supremum over w₀ gives Σ_N at (x,u).

**2.**
- Every y ∈ Succ(x,u) lies in R^r, so P_N gives V_N(y) ≤ V_{N−1}(y) there; taking suprema over Succ(x,u) gives Σ_N.
- *Singleton successor sets.* If Succ(x,u) = {g(x,u)} on Z, every supremum over W(x,u) of a function of the successor is its value at g(x,u). By induction on N, with Lemma 4.0 and Lemma 0(b), V^r_N is the value V_N of the nominal problem P_g = (X, U, g, Z, ℓ, V_f, X_f), and R^r is the reach set R of P_g. So Σ_N at (x,u) reads V_N(g(x,u)) ≤ V_{N−1}(g(x,u)). As (x,u) ranges over Z, this is P_N, and it is also Λ(N−1,1) for P_g, i.e. S_N of P_g (Lemma 1.1(4)). With 1, RS_N ⇔ S_N(P_g).
- *Counterexample, feasibility-only.* Let x have one input with Succ = {y_1, y_2}, where y_1, y_2 have no inputs and X_f = {y_2}. Then Σ_1 holds: the only successor set is not contained in X^r_0, so the condition is vacuous. But P_1 fails at y_2: V_1(y_2) = ∞ > V_0(y_2) = 0.
- *Counterexample with finite costs, E_R.* States x, y_1, y_2, s. Inputs: x has Succ = {y_1,y_2} with ℓ = 0; y_1 → y_1 with ℓ = 0; y_2 → s with ℓ = 1; s → s with ℓ = 0. Terminal data: X_f = {y_1,y_2,s}, V_f(y_1) = 5, V_f(y_2) = V_f(s) = 0.
  - Then V_0 = (∞,5,0,0) and V_1 = V_2 = (5,5,1,0) on (x,y_1,y_2,s).
  - Σ_1 holds: max(5,1) ≤ max(5,0), 5 ≤ 5, and 0 ≤ 0.
  - P_1 fails at y_2: 1 > 0.
  - In closed-loop terms: after the disturbance sends x to y_2, the re-optimised policy (cost 1) need only beat the worst-case promise 5 of the old policy, not V_0(y_2) = 0.

**3.**
- For y ∈ X, V_{N+1}(y) = inf_u [ℓ + sup_{Succ(y,u)} V_N] ≤ inf_u [ℓ + sup_{Succ(y,u)} V_{N−1}] = V_N(y), by Σ_N at (y,u).
- A pointwise inequality on X implies the successor-set inequality.

**4.**
- *Existence.* Define π_{k+1} recursively. If J_N(x_k,π_k) < ∞, RS_N applied to π_k, to the disturbance w_k = ω_k(x_k,u_k) ∈ W(x_k,u_k) and to δ = ε_k gives π_{k+1} ∈ Π_N(x_{k+1}) with the required inequality, and then J_N(x_{k+1},π_{k+1}) < ∞ again.
- *Bounds.* By induction every J_N(x_k,π_k) is finite, so the inequality can be summed over k < K. (x_k,u_k) ∈ Z because u_k is the first input of a policy at x_k, and x_k ∈ X^r_N because π_k ∈ Π_N(x_k). If ℓ, V_f ≥ 0, then J ≥ 0, the partial sums of Σ_k ℓ(x_k,u_k) are bounded by J_N(x_0,π_0) + Σ_k ε_k, and 0 ≤ σ(x_k) ≤ ℓ(x_k,u_k) → 0.
- *Converse.* This is the negation of RS_N, with ε_0 = δ.

**5.** With ℓ ≡ 0 and V_f ≡ 0 every policy costs 0, so V^r_M = 0 on X^r_M and +∞ elsewhere. Since W(x,u) ≠ ∅, sup_{Succ(x,u)} V^r_M is 0 if Succ(x,u) ⊆ X^r_M and +∞ otherwise. So Σ_N at (x,u) says: if Succ(x,u) ⊆ X^r_{N−1}, then Succ(x,u) ⊆ X^r_N. This is RSF_N at (x,u). ∎

---

## 5. Theorem 5 — Exponential horizons and PSPACE-completeness of robust recursive feasibility

**Setting.** A *finite robust feasibility system*:
- a finite set X (n = |X|);
- for each x, a finite list of non-empty successor sets Succ(x,u) ⊆ X, for u ∈ U(x) (possibly none);
- a terminal set X_f.

This is Theorem 4 with ℓ ≡ 0, V_f ≡ 0 and finite disturbance sets. Define:
- X_0 = X_f and X_{N+1} = CPre(X_N) := { x : ∃u, Succ(x,u) ⊆ X_N }.
- RSF_N as in Theorem 4(5), and the onset N^r_S = min { N ≥ 1 : RSF_N }.
- *Nominal* systems are those in which all successor sets are singletons.
- **ROB-RF**: given such a system explicitly (all successor sets listed), does RSF_N hold for some N ≥ 1? **NOM-RF**: the same question for nominal systems. Variants: N given in binary.

**Theorem 5.**
1. *(Dichotomy, upper bound.)* RSF_N ⇒ RSF_{N+1}. RSF_N holds for some N iff (X_N) is eventually constant, and then N^r_S ≤ 2^n.
2. *(Exponential onsets.)* For every k ≥ 1 the dual-rail counter C_k, which has n = 2k states and is defined below, has X_N = enc(min(N, 2^k − 1)) and **N^r_S = 2^k = 2^{n/2}**.
3. *(Monotone networks.)* A map F : 2^X → 2^X is CPre of some finite robust feasibility system on X iff F is monotone (Y ⊆ Y′ ⇒ F(Y) ⊆ F(Y′)) and F(∅) = ∅. So the maps CPre are exactly the monotone Boolean networks on X with F(∅) = ∅.
4. *(Complexity.)* ROB-RF is **PSPACE-complete**, also with N given in binary. NOM-RF is decidable in **polynomial time**, also with N in binary. Its combinatorial components, numbered 5.4a–c in the statements document, are the membership criterion (∃N RSF_N) ⇔ RSF_{2^n} ⇔ X_{2^n} = X_{2^n+1}, the dual-rail simulation (Lemma 5.2), and the nominal reduction to Y_N = X_N ∩ R; all three are proved below.
5. *(Nominal contrast.)* Let R = ⋃_{x,u} Succ(x,u) and m = |R| ≤ n.
   - For nominal systems, if RSF_N holds for some N, then N^r_S ≤ 2^m (proof below).
   - For n ≥ 2, the *Wielandt system* W_n has N^r_S = (n−1)²+1. Its states are 0,…,n−1, with Succ(i,·) = {i+1} for i ≤ n−2, two inputs at n−1 with successor sets {0} and {1}, and X_f = {0}.

**Remark (quadratic nominal onsets).** For nominal systems with N^r_S < ∞, N^r_S ≤ (n−1)² + 2. This follows from the bound (n−1)² + 1 on the index of convergence of an n × n Boolean matrix (B. R. Heap and M. S. Lynn, *The structure of powers of nonnegative matrices I: the index of convergence*, SIAM J. Appl. Math. 14 (1966) 610–639; Š. Schwarz, *On the semigroup of binary relations on a finite set*, Czechoslovak Math. J. 20 (1970) 632–679), applied to the matrix A of the nominal case below: if A^k = A^{k+p} with p ≥ 1, the orbit (Y_N) is periodic from k, so an eventually constant orbit is constant from k, and N^r_S ≤ k + 1. So finite nominal onsets are at most quadratic, the Wielandt systems show that quadratic onsets occur, and robust onsets reach 2^{n/2} (item 2).

**The counter C_k.**
- States: rails p_i ("bit i is 1") and q_i ("bit i is 0") for 0 ≤ i < k. enc(c) = { p_i : bit_i(c) = 1 } ∪ { q_i : bit_i(c) = 0 }, and g(c) = min(c+1, 2^k − 1).
- Successor sets of p_i:
  - {p_0,…,p_{k−1}} (saturation);
  - {p_i, q_j} for j < i (bit i is 1 and a lower bit is 0);
  - {q_i, p_0,…,p_{i−1}} (bit i is 0 and all lower bits are 1).
- Successor sets of q_i:
  - {q_i, q_j} for j < i;
  - {p_0,…,p_i, q_m} for m > i (bits 0..i are 1 and a higher bit is 0).
- X_f = enc(0).

*Proof of 1.*
- (a) If RSF_N holds, then X_N ⊆ X_{N+1}: for x ∈ X_N = CPre(X_{N−1}), some Succ(x,u) ⊆ X_{N−1}; by RSF_N, Succ(x,u) ⊆ X_N, so x ∈ CPre(X_N) = X_{N+1}. (b) If X_{N−1} ⊆ X_N, then RSF_N holds. Together, RSF_N ⇒ X_N ⊆ X_{N+1} ⇒ RSF_{N+1}.
- *Eventually constant.* If RSF_N holds, then X_N ⊆ X_{N+1}, and since CPre is monotone, X_{N+s} ⊆ X_{N+s+1} for every s. A strictly increasing chain of subsets of X has at most n + 1 members, so X_{N+s} = X_{N+s+1} for some s, and then X_M = X_{N+s} for every M ≥ N + s. Conversely, if X_M = X_K for every M ≥ K, then X_K ⊆ X_{K+1}, and (b) gives RSF_{K+1}.
- *Bound.* Let X_M = X_K for every M ≥ K. Among the 2^n + 1 sets X_0,…,X_{2^n} two coincide, X_i = X_j with i < j ≤ 2^n. With d = j − i, X_{i+s} = X_{i+s+pd} for all s, p ≥ 0; taking p = K gives X_i = X_K = X_{i+1}. So X_i = X_{i+1} with i < 2^n, RSF_{i+1} holds by (b), and N^r_S ≤ i + 1 ≤ 2^n. ∎

*Proof of 2.* By the carry rule, bit i of c + 1 is bit i of c, flipped iff all bits of c below i are 1. We show CPre(enc(c)) = enc(g(c)) for every c < 2^k.
- *Rail p_i, c < 2^k − 1.* Bit i of c+1 equals b_i ⊕ [b_0 = … = b_{i−1} = 1], i.e. it is 1 iff "b_i = 1 and some lower bit is 0" or "b_i = 0 and all lower bits are 1". These are exactly the second and third kinds of successor sets; the saturation set does not fire because c ≠ 2^k − 1.
- *Rail q_i, c < 2^k − 1.* Bit i of c+1 is 0 iff "b_i = 0 and some lower bit is 0" or "b_0..b_i = 1". In the second case some higher bit is 0, because c < 2^k − 1.
- *Saturated state, c = 2^k − 1.* The saturation set fires for every p_i, and no successor set of any q_i fits, because enc(c) contains no q.
- *Orbit.* By induction X_N = enc(min(N, 2^k − 1)).
- *Violations for 1 ≤ N ≤ 2^k − 1.* Let c = N − 1 < 2^k − 1, and let t be the lowest bit of c equal to 0. The successor set {q_t, p_0,…,p_{t−1}} of p_t is contained in X_{N−1} = enc(c). By the carry rule, bit t of c + 1 is 1, so q_t ∉ enc(c+1) = X_N, and RSF_N fails.
- For N = 2^k, X_{N−1} = X_N = enc(2^k − 1), so RSF_{2^k} holds, and N^r_S = 2^k. ∎

*Proof of 3.* CPre is monotone, and CPre(∅) = ∅ because successor sets are non-empty. Conversely, let F be monotone with F(∅) = ∅, and give each x one input for every non-empty Z ⊆ X with x ∈ F(Z), with successor set Z. If x ∈ CPre(Y), some non-empty Z ⊆ Y has x ∈ F(Z) ⊆ F(Y). If x ∈ F(Y), then Y ≠ ∅, since F(∅) = ∅, and Z = Y gives x ∈ CPre(Y). ∎

*Proof of 4.*

**5.4a.** If RSF_N holds for some N, the proof of 1 gives i < 2^n with X_i = X_{i+1}; then (X_N) is constant from i on, so X_{2^n−1} = X_{2^n} = X_{2^n+1}, which gives RSF_{2^n} by (b) and X_{2^n} = X_{2^n+1}. Conversely, RSF_{2^n} is a case of ∃N RSF_N, and X_{2^n} = X_{2^n+1} makes (X_N) constant from 2^n on.

**Membership.** By 5.4a, RSF holds for some N iff RSF_{2^n} holds. Simulate the orbit for 2^n + 1 steps, keeping only the current set and an (n+1)-bit counter: polynomial space. The binary-N version is the same with N in place of 2^n.

**Hardness.** Let L ∈ PSPACE be decided by a deterministic single-tape Turing machine M in space s = p(|w|), with p a polynomial. We give a polynomial-time map w ↦ (robust system) with "w ∈ L ⇔ ∃N RSF_N". Assume M never leaves cells 1..s (end markers), and modify δ so that δ(q_acc,a) = (q_acc,a,0) and δ(q_rej,a) = (q_rej,a,0); this does not change acceptance.

*Lemma 5.1 (local network with a head toggle).* Let each cell i carry a symbol a_i, a head marker h_i ∈ Q ∪ {⊥} and a toggle t_i ∈ {0,1}. Update all cells synchronously by local rules that read cells i−1, i, i+1:
- the symbol is rewritten where the head is;
- the head marker moves as δ prescribes;
- the head's toggle is negated at every step unless the state is q_acc, and travels with the head when it moves; all other toggles are 0.

Then the network state at time N encodes M's configuration after N steps, and **the orbit is eventually constant iff M accepts w**.
- If M accepts, the accepting configuration is fixed: it stays, rewrites the same symbol, and its toggle is unchanged.
- Otherwise, at every step either the head marker moves or the head's toggle flips, so consecutive states always differ. ∎

Each next-state bit depends on O(1) bits of three cells, so it has a DNF of constant size (depending on M only).

*Lemma 5.2 (dual rail; 5.4b).* Let G : {0,1}^m → {0,1}^m (m ≥ 1) and let (Pos_j, Neg_j)_{j<m} be a DNF presentation of G: finite sets of terms t = (A,B) with A ∪ B ≠ ∅ such that G(b)_j = 1 iff b satisfies some t ∈ Pos_j, and G(b)_j = 0 iff b satisfies some t ∈ Neg_j. The dual-rail system DR has the states (j,1) and (j,0), the successor sets rails(t) = { (l,1) : l ∈ A } ∪ { (l,0) : l ∈ B } of (j,1) for t ∈ Pos_j and of (j,0) for t ∈ Neg_j, and X_f = enc(b_0) with enc(b) = { (l,b_l) : l < m }. Then CPre(enc b) = enc(G b) for every b; hence X_N = enc(G^N(b_0)), and (∃N ≥ 1, RSF_N) ⇔ (G^N(b_0))_N is eventually constant. Every G has a DNF presentation: its minterms form one.
*Proof.* rails(t) ⊆ enc(b) iff b satisfies t. So (j,1) ∈ CPre(enc b) iff b satisfies some t ∈ Pos_j, iff G(b)_j = 1, and (j,0) ∈ CPre(enc b) iff G(b)_j = 0. Hence CPre(enc b) = enc(G b), and the orbit follows by induction. By item 1, ∃N RSF_N iff (X_N) is eventually constant, and enc is injective. For the minterm presentation, take Pos_j = { minterm(b) : G(b)_j = 1 } and Neg_j = { minterm(b) : G(b)_j = 0 }, where minterm(b) = ({l : b_l = 1}, {l : b_l = 0}) is non-empty for m ≥ 1 and is satisfied exactly by b. ∎

In the reduction, each G_j and ¬G_j depends on O(1) bits, so the presentation of the network of Lemma 5.1 by DNFs in these bits has constant-size terms; a constant G_j is presented by the two terms b_1 and ¬b_1, placed in Pos_j if G_j ≡ 1 and in Neg_j if G_j ≡ 0.

Combining Lemmas 5.1 and 5.2 with item 1: RSF_N holds for some N ⇔ (X_N) is eventually constant ⇔ the network orbit is eventually constant ⇔ M accepts w. The system has O(s) states and successor sets of constant size, so the reduction is polynomial. For the binary-N version ask for RSF_{2^n}, which is equivalent by 5.4a.

**Nominal case (items 4 and 5).** Let the system be nominal, and put Y_N = X_N ∩ R.
- *Reduction to R (5.4c).* Every successor lies in R, so x ∈ Y_{N+1} iff x ∈ R and some successor of x lies in X_N, i.e. in Y_N: Y_{N+1} = Pre_R(Y_N), where Pre_R(Y) = { x ∈ R : some successor of x lies in Y }. Pre_R is defined pointwise, so it preserves arbitrary unions. For N ≥ 1, RSF_N ⇔ Y_{N−1} ⊆ Y_N: if RSF_N holds and y ∈ Y_{N−1}, then {y} is a successor set of some x with {y} ⊆ X_{N−1}, so {y} ⊆ X_N and y ∈ Y_N; conversely, if Y_{N−1} ⊆ Y_N, a successor set {y} ⊆ X_{N−1} has y ∈ Y_{N−1} ⊆ Y_N ⊆ X_N.
- *The bound 2^m (5.5(a)).* (Y_N) = (Pre_R^N(Y_0)) is an orbit in the 2^m subsets of R, and it is eventually constant when RSF_N holds for some N (item 1). The pigeonhole argument of item 1 gives i < 2^m with Y_i = Y_{i+1}; then RSF_{i+1} holds by 5.4c, and N^r_S ≤ i + 1 ≤ 2^m. In particular RSF_N holds for some N iff Y_{2^m} = Y_{2^m+1}.
- *Polynomial time.* Let A be the Boolean m×m matrix with A[y][z] = 1 iff some input of y ∈ R has successor z ∈ R, so that Y_{N+1} = A·Y_N.
  - NOM-RF: compute A^{2^m} by m Boolean squarings, then Y_{2^m} = A^{2^m}·Y_0 and Y_{2^m+1} = A·Y_{2^m}, and compare.
  - For a given N in binary: compute Y_{N−1} = A^{N−1}·Y_0 by repeated squaring in O(log N) multiplications, then Y_N = A·Y_{N−1}, and test Y_{N−1} ⊆ Y_N.

**The Wielandt system W_n (item 5).** Let S = { αn + γ(n−1) : α, γ ∈ ℕ } be the numerical semigroup generated by n and n − 1.
- *Feasible sets.* For every N and every state x: x ∈ X_N ⇔ (x = 0 and N = 0) or N + x ∈ n + S. By induction on N: X_0 = {0}; a state x ≤ n − 2 lies in X_{N+1} iff x + 1 ∈ X_N; and n − 1 lies in X_{N+1} iff 0 ∈ X_N or 1 ∈ X_N, i.e. iff N = 0, N ∈ n + S or N + 1 ∈ n + S, which holds iff N ∈ S, i.e. iff (N+1) + (n−1) ∈ n + S.
- *Two facts about S.* Every y ≥ (n−1)(n−2) lies in S: write y = q(n−1) + r with 0 ≤ r < n − 1; then q ≥ n − 2 ≥ r, and y = rn + (q − r)(n−1). And tn + 1 ∉ S for 0 ≤ t ≤ n − 3: an element αn + γ(n−1) with α + γ ≤ t is at most tn, and one with α + γ ≥ t + 1 is at least (t+1)(n−1) > tn + 1.
- *RSF at (n−1)² + 1.* For N ≥ (n−1)² + 1 and every x, N + x − n ≥ (n−1)(n−2), so N + x ∈ n + S and X_N = X. Hence RSF_{(n−1)²+1} holds.
- *Failures for 1 ≤ N ≤ (n−1)².* Every state is a successor, so RSF_N fails as soon as some y ∈ X_{N−1} is not in X_N: the singleton {y} is then a successor set contained in X_{N−1} but not in X_N. For N = 1 take y = 0: 0 ∈ X_0, and 1 ∉ n + S. For N ≥ 2 write N − 2 = qn + r with 0 ≤ r < n; then q ≤ n − 3, because N ≤ (n−1)². The state y = n − 1 − r has (N − 1) + y = n + qn, so y ∈ X_{N−1}, while N + y = n + (qn + 1) with qn + 1 ∉ S, so y ∉ X_N.

Hence N^r_S(W_n) = (n−1)² + 1. ∎

---

## 6. Theorem 6 — The sampling paradox in continuous-time MPC

**Setting (time-invariant control systems, abstract).**
- **Signals and states.** State set X. For each t ≥ 0 a set 𝒰_t of signals of duration t, with concatenation ⊕ : 𝒰_s × 𝒰_t → 𝒰_{s+t}. Every w ∈ 𝒰_{s+t} splits uniquely as w = u ⊕ v with u ∈ 𝒰_s and v ∈ 𝒰_t. The state map satisfies φ(x,∅) = x and φ(x,u⊕v) = φ(φ(x,u),v).
- **Admissibility and cost.** Admissibility satisfies 𝒜(x,u⊕v) ⇔ 𝒜(x,u) ∧ 𝒜(φ(x,u),v). The running cost satisfies c(x,u⊕v) = c(x,u) + c(φ(x,u),v). Terminal cost V_f, terminal set X_f.
- **Examples.** ODEs with measurable controls, constraints imposed along trajectories, and integral costs. Piecewise-constant controls with arbitrary switching times also fit; zero-order hold on a fixed grid does not split at arbitrary times.
- **Derived objects.** A_T(x), J_T, V_T(x) ∈ [−∞,∞] and R_t = { φ(x,u) : u ∈ 𝒰_t, 𝒜(x,u) } are defined as in §0.
- **Sampled-data MPC** with horizon T and sampling period δ ∈ (0,T]: plan over duration T, apply the first δ, re-plan.
- **SH(T,δ)**, defined for 0 < δ ≤ T; every statement about SH below assumes this. For all x, u = u′ ⊕ u″ ∈ A_T(x) with u′ ∈ 𝒰_δ, and all η > 0, there is v ∈ A_T(φ(x,u′)) with J_T(φ(x,u′),v) ≤ J_T(x,u) − c(x,u′) + η.

**Lemma 6.0 (continuous dynamic programming and diagonal).**
- (a) V_{s+t}(x) = inf { c(x,u) + V_t(φ(x,u)) : u ∈ 𝒰_s, 𝒜(x,u) }.
- (b) R_{s+t} ⊆ R_t.
- (c) Let Λ_δ(α,β) mean V_{α+δ} ≤ V_α on R_β. Then Λ_δ(α,β) ⇒ Λ_δ(α+γ, β−γ) for 0 ≤ γ ≤ β, and Λ_δ(α,β) ⇒ Λ_δ(α,β′) for β′ ≥ β.

*Proof.*
- (a) As Lemma 0(b), splitting at s.
- (b) Take the last t time units of a trajectory of duration s+t.
- (c) For y ∈ R_{β−γ} and admissible u ∈ 𝒰_γ, φ(y,u) ∈ R_β. So c + V_{α+δ}(φ) ≤ c + V_α(φ); take the infimum and use (a). The second claim follows from (b). ∎

**Theorem 6.**
1. *(Exact condition.)* SH(T,δ) ⇔ V_T ≤ V_{T−δ} on R_δ.
2. *(Every longer horizon.)* SH(T,δ) ⇒ SH(T′,δ) for every real T′ ≥ T.
3. *(Multiples of the sampling period.)* SH(T,δ) ⇒ SH(T + (k−1)δ, kδ) for every integer k ≥ 1.
4. *(Fractions fail.)* Fix 0 < ε < 1 and 0 < a < 1, and consider the system ROT(ε,a,·):
   - state space ℂ, the plane ℝ²; the signals of duration t are the measurable u : [0,t) → [−ε,ε];
   - flow φ(z,u) = exp(2πi(t + ∫_0^t u)) · z, the solution at time t of ż = 2πi(1 + u(t)) z, i.e. of ẋ = 2π(1 + u(t)) J x on ℝ² with J the rotation by 90°;
   - no state constraints;
   - terminal set the closed sector X_f = { r · exp(2πiθ) : r ≥ 0, 0 ≤ θ ≤ a };
   - costs (i) c ≡ 0, V_f ≡ 0, or (ii) c = ∫u², V_f ≡ 0.

   Then:
   - (a) SH(T,m) holds for every integer m ≥ 1 and every T ≥ m.
   - (b) Let T_c := (1−a)/(2ε) and D_ε := ⋃_{m≥1} [m/(1+ε), m/(1−ε)]. SH(T,δ) fails whenever δ ≤ T < T_c and δ ∉ D_ε. In particular SH(T,1/2) fails for every T ∈ [1/2, T_c).
   - (c) In case (i), SH(T,δ) ⇔ (δ ∈ D_ε or T ≥ T_c).

   Hence the least admissible horizon is 1 for sampling period 1 but at least T_c for sampling period 1/2. T_c is arbitrarily large as ε → 0; for example ε = 1/100 and a = 1/2 give T_c = 25.
5. *(Where the paradox lives.)* If V_δ ≤ V_0 on R_T (a duration-δ weak terminal condition on X_f ∩ R_T), then SH(T,δ).

*Proof.*

**1.** As Theorem 2(1) with b = 1, with "first input" replaced by "signal on [0,δ)".
- (⇐) The tail u″ ∈ A_{T−δ}(y) has cost J_T − c(x,u′). Since V_T(y) ≤ V_{T−δ}(y) ≤ J_{T−δ}(y,u″), there is v ∈ A_T(y) with J_T(y,v) ≤ J_{T−δ}(y,u″) + η.
- (⇒) For y = φ(x_0,u′) ∈ R_δ and t ∈ A_{T−δ}(y), apply SH to u′ ⊕ t.

**2.** By 1, SH(T,δ) is Λ_δ(T−δ, δ). By Lemma 6.0(c), it implies Λ_δ(T−δ, δ + (T′−T)) (a larger β) and then Λ_δ(T−δ + (T′−T), δ) (γ = T′ − T), which is Λ_δ(T′−δ, δ) = SH(T′,δ).

**3.** By 1 and Lemma 6.0(c), SH(T,δ) = Λ_δ(T−δ, δ) gives Λ_δ(T−δ, kδ), and then Λ_δ(T−δ+jδ, kδ−jδ) for j = 0,…,k−1. For y ∈ R_{kδ} ⊆ R_{(k−j)δ} this says V_{T−δ+(j+1)δ}(y) ≤ V_{T−δ+jδ}(y). Chaining over j gives V_{T+(k−1)δ}(y) ≤ V_{T−δ}(y) on R_{kδ}, which is SH(T+(k−1)δ, kδ) by 1, since (T + (k−1)δ) − kδ = T − δ.

**4.** Measure angles in turns, and write e(θ) = exp(2πiθ).
- *Trajectories.* For z = r·e(θ) and a signal u of duration t, φ(z,u) = r·e(θ + t + ∫u), with |∫u| ≤ εt. Every σ with |σ| ≤ εt is ∫u for the constant signal σ/t on [0,t) (the zero signal if t = 0). The zero signal of duration t turns every state by t turns at zero cost, for both costs; so R_t = ℂ, since y = φ(e(−t)·y, 0).
- *(a)* Let m ≥ 1 be an integer, T ≥ m and u″ ∈ A_{T−m}(y). The zero signal 0_m of duration m turns y by m whole turns, so φ(y,0_m) = y, at zero cost. Hence 0_m ⊕ u″ ∈ A_T(y) has the cost of u″, V_T(y) ≤ V_{T−m}(y) for every y, and SH(T,m) holds by 1.
- *(b)* Let 0 < δ ≤ T < T_c with δ ∉ D_ε, and let n = ⌊δ(1+ε)⌋. Then n < δ(1−ε): otherwise n ≥ 1 and δ(1−ε) ≤ n ≤ δ(1+ε), i.e. δ ∈ D_ε. So n < δ(1−ε) ≤ δ(1+ε) < n + 1. Because 2εT < 1 − a and a > 0, the inequalities
  - n + a − T(1−ε) < θ₀ < n + 1 − T(1+ε), and
  - −(T−δ)(1+ε) < θ₀ < a − (T−δ)(1−ε)

  have a common solution θ₀. Let y = e(θ₀).
  - A_{T−δ}(y) ≠ ∅: σ = max(−θ₀ − (T−δ), −ε(T−δ)) satisfies |σ| ≤ ε(T−δ) and 0 ≤ θ₀ + (T−δ) + σ ≤ a, so a signal of duration T − δ with integral σ steers y into X_f.
  - A_T(y) = ∅: a signal of duration T ends at the angle θ₀ + T + ∫u with |∫u| ≤ εT, and n + a < θ₀ + T + ∫u < n + 1, which is not in [0,a] + ℤ.

  Hence V_T(y) = ∞ > V_{T−δ}(y) with y ∈ R_δ, and SH(T,δ) fails by 1. Finally 1/2 ∉ D_ε, since 1/2 ∈ [m/(1+ε), m/(1−ε)] would need m ≤ (1+ε)/2 < 1.
- *(c)* With cost (i) all costs are 0. If δ ∉ D_ε and T < T_c, SH(T,δ) fails by (b). If δ ∈ D_ε, pick an integer m ≥ 1 with δ(1−ε) ≤ m ≤ δ(1+ε). A signal u′ of duration δ with ∫u′ = m − δ (|m − δ| ≤ εδ) turns every state by exactly m turns, so u′ ⊕ u″ ∈ A_T(y) for every u″ ∈ A_{T−δ}(y), and V_T(y) ≤ V_{T−δ}(y). If T ≥ T_c, every y = r·e(θ) has A_T(y) ≠ ∅: with k = ⌊θ + T + εT⌋ and f = θ + T + εT − k ∈ [0,1), take σ = εT if f ≤ a and σ = εT − (f − a) otherwise; then |σ| ≤ εT, because f − a < 1 − a ≤ 2εT, and θ + T + σ − k ∈ [0,a]. So V_T ≡ 0 ≤ V_{T−δ}. In both cases SH(T,δ) holds by 1.

**5.** Λ_δ(0,T) is V_δ ≤ V_0 on R_T. By Lemma 6.0(c) with γ = T − δ it gives Λ_δ(T−δ, δ) = SH(T,δ). ∎

**Reading.** By item 5, terminal conditions that hold for every duration (classical continuous-time terminal conditions) give SH(T,δ) for every δ ∈ (0,T]. The paradox therefore requires terminal sets that are not invariant for the relevant durations, which is exactly the regime of the paper's exact conditions.
