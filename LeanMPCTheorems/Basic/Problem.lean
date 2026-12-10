module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# D0.1–D0.3: problems, plans, costs, values, reach sets

Common setting (D0.1–D0.3).

* `MPC.Problem` — D0.1.
* `MPC.Problem.finalState` (φ), `MPC.Problem.Adm`, `MPC.Problem.cost` (J) — D0.2, defined by
  recursion on the horizon; `MPC.Problem.admSet` (A_N), `MPC.Problem.value` (V_N),
  `MPC.Problem.feasible` (X_N) — D0.2.
* `MPC.Problem.prefixState` — the prefix states `s_i` of D0.2, and the explicit form of D0.2:
  `MPC.Problem.adm_iff_explicit`, `MPC.Problem.cost_eq_explicit`.
* `MPC.Problem.reach` (R_b), `MPC.Problem.R` (R = R_1) — D0.3.

Plans of length `N` are tuples `Fin N → U`; input `0` is applied first.
Costs of plans are real numbers; optimal values are `EReal` with `⨅`.
-/

@[expose] public section

namespace MPC

/-- D0.1 (problem). A problem `P = (X, U, f, Z, ℓ, V_f, X_f)` over arbitrary state and input
types, without topology, compactness or sign assumptions. -/
structure Problem (X U : Type*) where
  /-- dynamics `f : X → U → X` -/
  f : X → U → X
  /-- state–input constraint set `Z ⊆ X × U` -/
  Z : Set (X × U)
  /-- stage cost `ℓ : X → U → ℝ` -/
  ℓ : X → U → ℝ
  /-- terminal cost `V_f : X → ℝ` -/
  Vf : X → ℝ
  /-- terminal set `X_f ⊆ X` -/
  Xf : Set X

namespace Problem

variable {X U : Type*} (P : Problem X U)

/-! ### D0.2: plans, admissibility, cost, value -/

/-- D0.2 (final state): `φ_0(x,u) = x` and `φ_{N+1}(x,u) = φ_N(f(x,u₀), tail u)`. -/
def finalState : (N : ℕ) → X → (Fin N → U) → X
  | 0, x, _ => x
  | N + 1, x, u => finalState N (P.f x (u 0)) (Fin.tail u)

/-- D0.2 (admissibility): `Adm_0(x,u) :⇔ x ∈ X_f` and
`Adm_{N+1}(x,u) :⇔ (x,u₀) ∈ Z ∧ Adm_N(f(x,u₀), tail u)`. -/
def Adm : (N : ℕ) → X → (Fin N → U) → Prop
  | 0, x, _ => x ∈ P.Xf
  | N + 1, x, u => (x, u 0) ∈ P.Z ∧ Adm N (P.f x (u 0)) (Fin.tail u)

/-- D0.2 (cost): `J_0(x,u) = V_f(x)` and `J_{N+1}(x,u) = ℓ(x,u₀) + J_N(f(x,u₀), tail u)`. -/
def cost : (N : ℕ) → X → (Fin N → U) → ℝ
  | 0, x, _ => P.Vf x
  | N + 1, x, u => P.ℓ x (u 0) + cost N (P.f x (u 0)) (Fin.tail u)

/-- D0.2 (admissible plans): `A_N(x) = { u : Adm_N(x,u) }`. -/
def admSet (N : ℕ) (x : X) : Set (Fin N → U) :=
  {u | P.Adm N x u}

/-- D0.2 (value): `V_N(x) = ⨅_{u ∈ A_N(x)} J_N(x,u) ∈ EReal` (the empty infimum is `⊤`). -/
noncomputable def value (N : ℕ) (x : X) : EReal :=
  ⨅ u ∈ P.admSet N x, (P.cost N x u : EReal)

/-- D0.2 (feasible set): `X_N = { x : A_N(x) ≠ ∅ }`. -/
def feasible (N : ℕ) : Set X :=
  {x | P.admSet N x ≠ ∅}

/-! ### D0.3: reach sets -/

/-- D0.3 (reach sets): `R_0 = X` and `R_{b+1} = { f(x,u) : x ∈ R_b, (x,u) ∈ Z }`. -/
def reach : ℕ → Set X
  | 0 => Set.univ
  | b + 1 => {y | ∃ x ∈ reach b, ∃ u, (x, u) ∈ P.Z ∧ P.f x u = y}

/-- D0.3: the one-step reach set `R = R_1`. -/
def R : Set X :=
  P.reach 1

/-! ### Prefix states and the explicit form of D0.2 -/

/-- D0.2 (prefix states): `s_0 = x` and `s_{i+1} = f(s_i, u_i)` for `i < N`.
The sequence is indexed by `ℕ`; for `i ≥ N` it stays at `s_N` (only the
values `s_i` with `i ≤ N` are used). -/
def prefixState {N : ℕ} (x : X) (u : Fin N → U) : ℕ → X
  | 0 => x
  | i + 1 => if h : i < N then P.f (prefixState x u i) (u ⟨i, h⟩) else prefixState x u i

section API

variable {N : ℕ}

@[simp]
theorem prefixState_zero (x : X) (u : Fin N → U) : P.prefixState x u 0 = x :=
  rfl

/-- The defining recursion of the prefix states: `s_{i+1} = f(s_i, u_i)` for `i < N`. -/
theorem prefixState_succ_of_lt (x : X) (u : Fin N → U) {i : ℕ} (h : i < N) :
    P.prefixState x u (i + 1) = P.f (P.prefixState x u i) (u ⟨i, h⟩) := by
  rw [prefixState, dite_eq_left h]

theorem prefixState_succ_of_le (x : X) (u : Fin N → U) {i : ℕ} (h : N ≤ i) :
    P.prefixState x u (i + 1) = P.prefixState x u i := by
  rw [prefixState, dite_eq_right (Nat.not_lt.2 h)]

/-- `s_{i+1} = f(s_i, u_i)` for `i : Fin N`. -/
theorem prefixState_fin_succ (x : X) (u : Fin N → U) (i : Fin N) :
    P.prefixState x u (i + 1) = P.f (P.prefixState x u i) (u i) :=
  P.prefixState_succ_of_lt x u i.isLt

/-- Prefix states seen from the second state: `s_{i+1}(x,u) = s_i(f(x,u₀), tail u)`. -/
theorem prefixState_succ_eq_tail (x : X) (u : Fin (N + 1) → U) (i : ℕ) :
    P.prefixState x u (i + 1) = P.prefixState (P.f x (u 0)) (Fin.tail u) i := by
  induction i with
  | zero =>
    rw [P.prefixState_succ_of_lt x u (Nat.succ_pos N)]
    rfl
  | succ i ih =>
    by_cases h : i < N
    · rw [P.prefixState_succ_of_lt x u (by omega : i + 1 < N + 1), ih,
        P.prefixState_succ_of_lt _ _ h]
      rfl
    · rw [P.prefixState_succ_of_le x u (by omega : N + 1 ≤ i + 1), ih,
        P.prefixState_succ_of_le _ _ (by omega : N ≤ i)]

/-- The final state is the last prefix state: `φ_N(x,u) = s_N`. -/
theorem finalState_eq_prefixState (N : ℕ) (x : X) (u : Fin N → U) :
    P.finalState N x u = P.prefixState x u N := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih => rw [finalState, ih, P.prefixState_succ_eq_tail]

theorem mem_admSet {x : X} {u : Fin N → U} : u ∈ P.admSet N x ↔ P.Adm N x u :=
  Iff.rfl

theorem mem_feasible_iff {x : X} : x ∈ P.feasible N ↔ (P.admSet N x).Nonempty := by
  rw [feasible, Set.mem_ofPred_eq, Set.nonempty_iff_ne_empty]

theorem value_le_cost {x : X} {u : Fin N → U} (hu : u ∈ P.admSet N x) :
    P.value N x ≤ P.cost N x u :=
  iInf₂_le u hu

theorem le_value_iff {x : X} {a : EReal} :
    a ≤ P.value N x ↔ ∀ u ∈ P.admSet N x, a ≤ P.cost N x u :=
  le_iInf₂_iff

/-- The value is `⊤` exactly off the feasible set (an infimum over the empty set is `+∞`). -/
theorem value_eq_top_iff {x : X} : P.value N x = ⊤ ↔ x ∉ P.feasible N := by
  rw [mem_feasible_iff, Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, value,
    iInf₂_eq_top]
  exact forall_congr' fun u => ⟨fun h hu => EReal.coe_ne_top _ (h hu), fun h hu => (h hu).elim⟩

theorem value_lt_top_iff {x : X} : P.value N x < ⊤ ↔ x ∈ P.feasible N := by
  rw [lt_top_iff_ne_top, Ne, value_eq_top_iff, not_not]

@[simp]
theorem reach_zero : P.reach 0 = Set.univ :=
  rfl

theorem mem_reach_succ {b : ℕ} {y : X} :
    y ∈ P.reach (b + 1) ↔ ∃ x ∈ P.reach b, ∃ u, (x, u) ∈ P.Z ∧ P.f x u = y :=
  Iff.rfl

end API

/-- D0.2, explicit form of admissibility:
`u ∈ A_N(x) ⇔ (∀ i < N, (s_i,u_i) ∈ Z) ∧ s_N ∈ X_f`, where `s` are the prefix states. -/
theorem adm_iff_explicit (N : ℕ) (x : X) (u : Fin N → U) :
    u ∈ P.admSet N x ↔
      (∀ i : Fin N, (P.prefixState x u i, u i) ∈ P.Z) ∧ P.prefixState x u N ∈ P.Xf := by
  induction N generalizing x with
  | zero =>
    simp only [admSet, Set.mem_ofPred_eq, Adm, IsEmpty.forall_iff, true_and, prefixState_zero]
  | succ N ih =>
    simp only [admSet, Set.mem_ofPred_eq] at ih
    simp only [admSet, Set.mem_ofPred_eq, Adm, ih, Fin.forall_fin_succ, Fin.val_zero,
      prefixState_zero, Fin.val_succ, P.prefixState_succ_eq_tail, Fin.tail, and_assoc]

/-- D0.2, explicit form of the cost: `J_N(x,u) = V_f(s_N) + Σ_{i<N} ℓ(s_i,u_i)`. -/
theorem cost_eq_explicit (N : ℕ) (x : X) (u : Fin N → U) :
    P.cost N x u = P.Vf (P.prefixState x u N) + ∑ i : Fin N, P.ℓ (P.prefixState x u i) (u i) := by
  induction N generalizing x with
  | zero => simp [cost]
  | succ N ih =>
    rw [cost, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, prefixState_zero, Fin.val_succ, P.prefixState_succ_eq_tail, Fin.tail]
    ring

end Problem

end MPC
