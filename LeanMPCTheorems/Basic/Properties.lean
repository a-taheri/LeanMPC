module

public import LeanMPCTheorems.Basic.Lemma0

/-!
# Terminal laws, `F_N`, `WTC_N`, special classes, shifted plan

* Terminal laws: `MPC.Problem.TerminalLawAt`, `MPC.Problem.TerminalLaw` (conditions (2)).
* Definition 1: `MPC.Problem.ShiftProp` (`F_N`, for `N ≥ 1`, written `[NeZero N]`) and
  `MPC.Problem.WTC` (`WTC_N`).
* Special classes: `MPC.Problem.IsFeasibilityOnly`, `MPC.Problem.feasibilityOnly`,
  `MPC.Problem.StrongFeasible`, `MPC.Digraph.problem` (`P(V,E,T)`).
* Shifted plan: `MPC.Problem.shiftedPlan` (`u⁺`, the shifted plan (3), horizon `N = M + 1 ≥ 1`).

Further lemmas: `MPC.Digraph.adm_iff_walk` ("its plans are walks"),
`MPC.Problem.shiftedPlan_mem_admSet_iff`, `MPC.Problem.cost_shiftedPlan`,
`MPC.Problem.shiftedPlan_of_terminalLawAt`.
The hypothesis `N ≥ 1` is written `[NeZero N]`.
-/

@[expose] public section

namespace MPC

namespace Problem

variable {X U : Type*} (P : Problem X U)

/-! ### Terminal law -/

/-- `κ_f` satisfies (2) at the state `x`:
(2a) `(x, κ_f(x)) ∈ Z`; (2b) `f(x, κ_f(x)) ∈ X_f`; (2c) `ℓ(x, κ_f(x)) + V_f(f(x, κ_f(x))) ≤ V_f(x)`. -/
def TerminalLawAt (κf : X → U) (x : X) : Prop :=
  (x, κf x) ∈ P.Z ∧ P.f x (κf x) ∈ P.Xf ∧ P.ℓ x (κf x) + P.Vf (P.f x (κf x)) ≤ P.Vf x

/-- Terminal law: `κ_f : X → U` satisfies (2) on `S ⊆ X` if every `x ∈ S`
satisfies (2). -/
def TerminalLaw (κf : X → U) (S : Set X) : Prop :=
  ∀ x ∈ S, P.TerminalLawAt κf x

/-! ### Feasible descent property (Definition 1) -/

/-- Feasible descent property `F_N` (Definition 1), `N ≥ 1`:
`∀x ∀u ∈ A_N(x) ∀δ > 0 ∃v ∈ A_N(f(x,u₀)): J_N(f(x,u₀),v) ≤ J_N(x,u) − ℓ(x,u₀) + δ`.
The hypothesis `N ≥ 1` is the instance `[NeZero N]`, which provides the index `0 : Fin N`. -/
def ShiftProp (N : ℕ) [NeZero N] : Prop :=
  ∀ x : X, ∀ u ∈ P.admSet N x, ∀ δ : ℝ, 0 < δ →
    ∃ v ∈ P.admSet N (P.f x (u 0)),
      P.cost N (P.f x (u 0)) v ≤ P.cost N x u - P.ℓ x (u 0) + δ

/-! ### Weak terminal condition (Definition 1) -/

/-- Weak terminal condition `WTC_N` (Definition 1), for `N ∈ ℕ`:
`∀y ∈ X_f ∩ R_N ∀δ > 0 ∃v: (y,v) ∈ Z ∧ f(y,v) ∈ X_f ∧ ℓ(y,v) + V_f(f(y,v)) ≤ V_f(y) + δ`. -/
def WTC (N : ℕ) : Prop :=
  ∀ y ∈ P.Xf ∩ P.reach N, ∀ δ : ℝ, 0 < δ →
    ∃ v : U, (y, v) ∈ P.Z ∧ P.f y v ∈ P.Xf ∧ P.ℓ y v + P.Vf (P.f y v) ≤ P.Vf y + δ

/-! ### Special classes -/

/-- `P` is a feasibility-only problem: `ℓ ≡ 0` and `V_f ≡ 0`. -/
def IsFeasibilityOnly : Prop :=
  (∀ x u, P.ℓ x u = 0) ∧ ∀ x, P.Vf x = 0

/-- The feasibility-only version of `P`: the same `f`, `Z` and `X_f`, with `ℓ ≡ 0` and
`V_f ≡ 0`. -/
def feasibilityOnly : Problem X U where
  f := P.f
  Z := P.Z
  ℓ := fun _ _ => 0
  Vf := fun _ => 0
  Xf := P.Xf

/-- Strong feasibility at `N` (`N ≥ 1`) is `F_N` of the feasibility-only version. -/
def StrongFeasible (N : ℕ) [NeZero N] : Prop :=
  P.feasibilityOnly.ShiftProp N

theorem feasibilityOnly_isFeasibilityOnly : P.feasibilityOnly.IsFeasibilityOnly :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem adm_feasibilityOnly (N : ℕ) (x : X) (u : Fin N → U) :
    P.feasibilityOnly.Adm N x u ↔ P.Adm N x u := by
  induction N generalizing x with
  | zero => exact Iff.rfl
  | succ N ih =>
    simp only [Adm]
    rw [ih]
    rfl

/-! ### Closed-loop sequences -/

/-- The shifted plan (3), horizon `N = M + 1`: `u⁺ = Fin.snoc (tail u) (κ_f(φ_N(x,u)))`, that is
`(u_1, …, u_{N−1}, κ_f(φ_N(x,u)))`. -/
def shiftedPlan (M : ℕ) (κf : X → U) (x : X) (u : Fin (M + 1) → U) : Fin (M + 1) → U :=
  Fin.snoc (Fin.tail u) (κf (P.finalState (M + 1) x u))

section ShiftedPlan

variable (M : ℕ) (κf : X → U) (x : X) (u : Fin (M + 1) → U)

/-- For an admissible `u`, the shifted plan is admissible at `f(x,u₀)` iff `κ_f` satisfies
(2a) and (2b) at `φ_N(x,u)`. -/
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

/-- If `u ∈ A_N(x)` and `κ_f` satisfies (2) at `φ_N(x,u)`, then `u⁺ ∈ A_N(f(x,u₀))` and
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

/-! ### Digraph problems -/

namespace Digraph

/-- Digraph problem `P(V,E,T)` (Section 3), for a finite type `V`, a relation `E` on `V` and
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

/-- The plans of a digraph problem are walks: `u ∈ A_N(x)` iff the vertex sequence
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
