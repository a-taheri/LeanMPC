module

public import LeanMPCTheorems.Basic.Lemma0

/-!
# D0.4–D0.8: terminal laws, `S_N`, `WTC_N`, special classes, closed loop

* D0.4: `MPC.Problem.TerminalLawAt`, `MPC.Problem.TerminalLaw` (conditions (4)–(6)).
* D0.5: `MPC.Problem.ShiftProp` (`S_N`, for `N ≥ 1`, written `[NeZero N]`).
* D0.6: `MPC.Problem.WTC` (`WTC_N`).
* D0.7: `MPC.Problem.IsFeasibilityOnly`, `MPC.Problem.feasibilityOnly`,
  `MPC.Problem.StrongFeasible`, `MPC.Digraph.problem` (`P(V,E,T)`).
* D0.8: `MPC.Problem.shiftedPlan` (`u⁺`), `MPC.Problem.IsClosedLoop`
  (horizon `N = M + 1 ≥ 1`).

Further lemmas: `MPC.Problem.strongFeasible_iff`,
`MPC.Digraph.adm_iff_walk` ("its plans are walks"), `MPC.Problem.shiftedPlan_mem_admSet_iff`,
`MPC.Problem.cost_shiftedPlan`, `MPC.Problem.shiftedPlan_of_terminalLawAt`.
The hypothesis `N ≥ 1` is written `[NeZero N]`; `MPC.neZero_iff_one_le` relates the two forms.
-/

@[expose] public section

namespace MPC

/-- The hypothesis "`N ≥ 1`" of D0.5 and D0.7 is the instance `[NeZero N]`
(which provides the first index `0 : Fin N`). The two formulations are equivalent. -/
theorem neZero_iff_one_le (N : ℕ) : NeZero N ↔ 1 ≤ N := by
  rw [neZero_iff, Nat.one_le_iff_ne_zero]

namespace Problem

variable {X U : Type*} (P : Problem X U)

/-! ### D0.4: terminal law -/

/-- D0.4: `κ_f` satisfies (4)–(6) at the state `x`:
(4) `(x, κ_f(x)) ∈ Z`; (5) `f(x, κ_f(x)) ∈ X_f`; (6) `ℓ(x, κ_f(x)) + V_f(f(x, κ_f(x))) ≤ V_f(x)`. -/
def TerminalLawAt (κf : X → U) (x : X) : Prop :=
  (x, κf x) ∈ P.Z ∧ P.f x (κf x) ∈ P.Xf ∧ P.ℓ x (κf x) + P.Vf (P.f x (κf x)) ≤ P.Vf x

/-- D0.4 (terminal law): `κ_f : X → U` satisfies (4)–(6) on `S ⊆ X` if every `x ∈ S`
satisfies (4)–(6). -/
def TerminalLaw (κf : X → U) (S : Set X) : Prop :=
  ∀ x ∈ S, P.TerminalLawAt κf x

/-! ### D0.5: shift property -/

/-- D0.5 (shift property `S_N`, `N ≥ 1`):
`∀x ∀u ∈ A_N(x) ∀δ > 0 ∃v ∈ A_N(f(x,u₀)): J_N(f(x,u₀),v) ≤ J_N(x,u) − ℓ(x,u₀) + δ`.
The hypothesis `N ≥ 1` is the instance `[NeZero N]`, which provides the index `0 : Fin N`. -/
def ShiftProp (N : ℕ) [NeZero N] : Prop :=
  ∀ x : X, ∀ u ∈ P.admSet N x, ∀ δ : ℝ, 0 < δ →
    ∃ v ∈ P.admSet N (P.f x (u 0)),
      P.cost N (P.f x (u 0)) v ≤ P.cost N x u - P.ℓ x (u 0) + δ

/-! ### D0.6: horizon-`N` weak terminal condition -/

/-- D0.6 (horizon-`N` weak terminal condition `WTC_N`, `N ∈ ℕ`):
`∀y ∈ X_f ∩ R_N ∀δ > 0 ∃v: (y,v) ∈ Z ∧ f(y,v) ∈ X_f ∧ ℓ(y,v) + V_f(f(y,v)) ≤ V_f(y) + δ`.
`WTC 1` is the weak terminal condition of the LeanMPC paper. -/
def WTC (N : ℕ) : Prop :=
  ∀ y ∈ P.Xf ∩ P.reach N, ∀ δ : ℝ, 0 < δ →
    ∃ v : U, (y, v) ∈ P.Z ∧ P.f y v ∈ P.Xf ∧ P.ℓ y v + P.Vf (P.f y v) ≤ P.Vf y + δ

/-! ### D0.7: special classes -/

/-- D0.7: `P` is a feasibility-only problem: `ℓ ≡ 0` and `V_f ≡ 0`. -/
def IsFeasibilityOnly : Prop :=
  (∀ x u, P.ℓ x u = 0) ∧ ∀ x, P.Vf x = 0

/-- D0.7: the feasibility-only version of `P`: the same `f`, `Z` and `X_f`, with `ℓ ≡ 0` and
`V_f ≡ 0`. -/
def feasibilityOnly : Problem X U where
  f := P.f
  Z := P.Z
  ℓ := fun _ _ => 0
  Vf := fun _ => 0
  Xf := P.Xf

/-- D0.7: strong feasibility at `N` (`N ≥ 1`) is `S_N` of the feasibility-only version. -/
def StrongFeasible (N : ℕ) [NeZero N] : Prop :=
  P.feasibilityOnly.ShiftProp N

theorem feasibilityOnly_isFeasibilityOnly : P.feasibilityOnly.IsFeasibilityOnly :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem feasibilityOnly_eq_self (h : P.IsFeasibilityOnly) : P.feasibilityOnly = P := by
  obtain ⟨hℓ, hV⟩ := h
  cases P
  simp only [feasibilityOnly, Problem.mk.injEq, true_and, and_true]
  exact ⟨funext fun x => funext fun u => (hℓ x u).symm, funext fun x => (hV x).symm⟩

theorem adm_feasibilityOnly (N : ℕ) (x : X) (u : Fin N → U) :
    P.feasibilityOnly.Adm N x u ↔ P.Adm N x u := by
  induction N generalizing x with
  | zero => exact Iff.rfl
  | succ N ih =>
    simp only [Adm]
    rw [ih]
    rfl

theorem cost_feasibilityOnly (N : ℕ) (x : X) (u : Fin N → U) :
    P.feasibilityOnly.cost N x u = 0 := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    rw [cost, ih]
    exact add_zero 0

/-- Strong feasibility at `N` means: every admissible plan can be followed, after its first
input, by some admissible plan of the same length. -/
theorem strongFeasible_iff (N : ℕ) [NeZero N] :
    P.StrongFeasible N ↔ ∀ x, ∀ u ∈ P.admSet N x, (P.admSet N (P.f x (u 0))).Nonempty := by
  constructor
  · intro h x u hu
    obtain ⟨v, hv, -⟩ := h x u ((P.adm_feasibilityOnly N x u).2 hu) 1 one_pos
    exact ⟨v, (P.adm_feasibilityOnly N _ v).1 hv⟩
  · intro h x u hu δ hδ
    obtain ⟨v, hv⟩ := h x u ((P.adm_feasibilityOnly N x u).1 hu)
    refine ⟨v, (P.adm_feasibilityOnly N _ v).2 hv, ?_⟩
    rw [cost_feasibilityOnly, cost_feasibilityOnly]
    change (0 : ℝ) ≤ 0 - 0 + δ
    linarith

/-! ### D0.8: closed-loop sequences -/

/-- D0.8 (shifted plan), horizon `N = M + 1`: `u⁺ = Fin.snoc (tail u) (κ_f(φ_N(x,u)))`, i.e.
`(u_1, …, u_{N−1}, κ_f(φ_N(x,u)))`. -/
def shiftedPlan (M : ℕ) (κf : X → U) (x : X) (u : Fin (M + 1) → U) : Fin (M + 1) → U :=
  Fin.snoc (Fin.tail u) (κf (P.finalState (M + 1) x u))

/-- D0.8 (closed-loop sequence; Definition 1 of the LeanMPC paper), horizon `N = M + 1 ≥ 1`:
for every `k`, `x_{k+1} = f(x_k, u_k 0)`, and if the shifted plan `u_k⁺` of `u_k` at `x_k` lies in
`A_N(x_{k+1})`, then `u_{k+1} ∈ A_N(x_{k+1})` and `J_N(x_{k+1},u_{k+1}) ≤ J_N(x_{k+1},u_k⁺)`. -/
def IsClosedLoop (M : ℕ) (κf : X → U) (x : ℕ → X) (u : ℕ → Fin (M + 1) → U) : Prop :=
  ∀ k : ℕ, x (k + 1) = P.f (x k) (u k 0) ∧
    (P.shiftedPlan M κf (x k) (u k) ∈ P.admSet (M + 1) (x (k + 1)) →
      u (k + 1) ∈ P.admSet (M + 1) (x (k + 1)) ∧
        P.cost (M + 1) (x (k + 1)) (u (k + 1)) ≤
          P.cost (M + 1) (x (k + 1)) (P.shiftedPlan M κf (x k) (u k)))

section ShiftedPlan

variable (M : ℕ) (κf : X → U) (x : X) (u : Fin (M + 1) → U)

theorem shiftedPlan_castSucc (i : Fin M) :
    P.shiftedPlan M κf x u (Fin.castSucc i) = u i.succ := by
  rw [shiftedPlan, Fin.snoc_castSucc]
  rfl

theorem shiftedPlan_last :
    P.shiftedPlan M κf x u (Fin.last M) = κf (P.finalState (M + 1) x u) := by
  rw [shiftedPlan, Fin.snoc_last]

/-- For an admissible `u`, the shifted plan is admissible at `f(x,u₀)` iff `κ_f` satisfies
(4) and (5) at `φ_N(x,u)`. -/
theorem shiftedPlan_mem_admSet_iff (hu : u ∈ P.admSet (M + 1) x) :
    P.shiftedPlan M κf x u ∈ P.admSet (M + 1) (P.f x (u 0)) ↔
      (P.finalState (M + 1) x u, κf (P.finalState (M + 1) x u)) ∈ P.Z ∧
        P.f (P.finalState (M + 1) x u) (κf (P.finalState (M + 1) x u)) ∈ P.Xf := by
  rw [mem_admSet, Adm, adm_iff_pre] at hu
  rw [mem_admSet, shiftedPlan, adm_snoc_iff]
  exact and_iff_right hu.2.1

/-- The cost of the shifted plan:
`J_N(f(x,u₀),u⁺) = J_N(x,u) − ℓ(x,u₀) + (ℓ(y,κ_f y) + V_f(f(y,κ_f y)) − V_f(y))`
with `y = φ_N(x,u)`. -/
theorem cost_shiftedPlan :
    P.cost (M + 1) (P.f x (u 0)) (P.shiftedPlan M κf x u) =
      P.cost (M + 1) x u - P.ℓ x (u 0) +
        (P.ℓ (P.finalState (M + 1) x u) (κf (P.finalState (M + 1) x u)) +
          P.Vf (P.f (P.finalState (M + 1) x u) (κf (P.finalState (M + 1) x u))) -
            P.Vf (P.finalState (M + 1) x u)) := by
  rw [shiftedPlan, cost_snoc, cost, cost_eq_prefixCost]
  simp only [finalState]
  ring

/-- If `u ∈ A_N(x)` and `κ_f` satisfies (4)–(6) at `φ_N(x,u)`, then `u⁺ ∈ A_N(f(x,u₀))` and
`J_N(f(x,u₀),u⁺) ≤ J_N(x,u) − ℓ(x,u₀)`. -/
theorem shiftedPlan_of_terminalLawAt (hu : u ∈ P.admSet (M + 1) x)
    (hκ : P.TerminalLawAt κf (P.finalState (M + 1) x u)) :
    P.shiftedPlan M κf x u ∈ P.admSet (M + 1) (P.f x (u 0)) ∧
      P.cost (M + 1) (P.f x (u 0)) (P.shiftedPlan M κf x u) ≤ P.cost (M + 1) x u - P.ℓ x (u 0) := by
  refine ⟨(P.shiftedPlan_mem_admSet_iff M κf x u hu).2 ⟨hκ.1, hκ.2.1⟩, ?_⟩
  rw [cost_shiftedPlan]
  linarith [hκ.2.2]

end ShiftedPlan

end Problem

/-! ### D0.7: digraph problems -/

namespace Digraph

/-- D0.7 (digraph problem `P(V,E,T)`), for a finite type `V`, a relation `E` on `V` and
`T ⊆ V`: `X = U = V`, `f(x,u) = u`, `Z = { (x,u) : E x u }`, `ℓ ≡ 0`, `V_f ≡ 0`, `X_f = T`. -/
def problem (V : Type*) [Fintype V] (E : V → V → Prop) (T : Set V) : Problem V V where
  f := fun _ u => u
  Z := {p | E p.1 p.2}
  ℓ := fun _ _ => 0
  Vf := fun _ => 0
  Xf := T

variable {V : Type*} [Fintype V] (E : V → V → Prop) (T : Set V)

theorem problem_isFeasibilityOnly : (problem V E T).IsFeasibilityOnly :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- The prefix states of a plan `u` at `x` in a digraph problem are the vertices of the
sequence `(x, u_0, …, u_{N−1})`. -/
theorem prefixState_eq {N : ℕ} (x : V) (u : Fin N → V) {i : ℕ} (hi : i ≤ N) :
    (problem V E T).prefixState x u i = (Fin.cons x u : Fin (N + 1) → V) ⟨i, Nat.lt_succ_of_le hi⟩ := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [Problem.prefixState_succ_of_lt _ _ _ (Nat.lt_of_succ_le hi)]
    rfl

/-- D0.7 ("its plans are walks"): `u ∈ A_N(x)` iff the vertex sequence
`w = (x, u_0, …, u_{N−1})` is a walk of `E` (`E w_i w_{i+1}` for `i < N`) that ends in `T`. -/
theorem adm_iff_walk {N : ℕ} (x : V) (u : Fin N → V) :
    (problem V E T).Adm N x u ↔
      (∀ i : Fin N, E ((Fin.cons x u : Fin (N + 1) → V) i.castSucc)
        ((Fin.cons x u : Fin (N + 1) → V) i.succ)) ∧
      (Fin.cons x u : Fin (N + 1) → V) (Fin.last N) ∈ T := by
  rw [← Problem.mem_admSet, Problem.adm_iff_explicit]
  refine and_congr (forall_congr' fun i => ?_) ?_
  · rw [prefixState_eq E T x u i.isLt.le, Fin.cons_succ]
    rfl
  · rw [prefixState_eq E T x u le_rfl]
    rfl

end Digraph

end MPC
