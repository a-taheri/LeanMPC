import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Constrained finite-horizon problems and plans

A `Problem X U` collects the data of a model predictive controller on an arbitrary state type `X`
and input type `U`: the dynamics, the mixed constraint set, the terminal set, the stage cost and
the terminal cost. A plan is a list of inputs. Admissibility, the final state and the cost of a
plan are defined by recursion on the list, hence dropping the first input of a plan is a
definitional step, and appending an input is the content of `admissible_snoc` and `cost_snoc`.

No topology, order or algebra is assumed on `X` and `U`.
-/

namespace LeanMPC

/-- Data of a model predictive controller. -/
structure Problem (X U : Type*) where
  /-- dynamics, `x⁺ = f x u` -/
  f : X → U → X
  /-- mixed constraints on state and input -/
  Z : Set (X × U)
  /-- terminal set -/
  Xf : Set X
  /-- stage cost -/
  ℓ : X → U → ℝ
  /-- terminal cost -/
  Vf : X → ℝ

namespace Problem

variable {X U : Type*} (P : Problem X U)

/-- State reached from `x` under the plan `us`. -/
def final : X → List U → X
  | x, [] => x
  | x, u :: us => final (P.f x u) us

@[simp] theorem final_nil (x : X) : P.final x [] = x := rfl

@[simp] theorem final_cons (x : X) (u : U) (us : List U) :
    P.final x (u :: us) = P.final (P.f x u) us := rfl

/-- A plan is admissible at `x` if every predicted pair of state and input satisfies the
constraints and the final state lies in the terminal set. -/
def Admissible : X → List U → Prop
  | x, [] => x ∈ P.Xf
  | x, u :: us => (x, u) ∈ P.Z ∧ Admissible (P.f x u) us

@[simp] theorem admissible_nil (x : X) : P.Admissible x [] ↔ x ∈ P.Xf := Iff.rfl

@[simp] theorem admissible_cons (x : X) (u : U) (us : List U) :
    P.Admissible x (u :: us) ↔ (x, u) ∈ P.Z ∧ P.Admissible (P.f x u) us := Iff.rfl

/-- Cost of a plan: the stage costs along the prediction plus the terminal cost. -/
def cost : X → List U → ℝ
  | x, [] => P.Vf x
  | x, u :: us => P.ℓ x u + cost (P.f x u) us

@[simp] theorem cost_nil (x : X) : P.cost x [] = P.Vf x := rfl

@[simp] theorem cost_cons (x : X) (u : U) (us : List U) :
    P.cost x (u :: us) = P.ℓ x u + P.cost (P.f x u) us := rfl

/-- The final state of an admissible plan lies in the terminal set. -/
theorem final_mem_Xf {x : X} {us : List U} (h : P.Admissible x us) : P.final x us ∈ P.Xf := by
  induction us generalizing x with
  | nil => exact h
  | cons u us ih =>
    obtain ⟨-, h2⟩ := h
    exact ih h2

/-- Appending an input that is admissible at the final state and keeps it in the terminal set. -/
theorem admissible_snoc {x : X} {us : List U} {v : U} (h : P.Admissible x us)
    (hv : (P.final x us, v) ∈ P.Z) (hf : P.f (P.final x us) v ∈ P.Xf) :
    P.Admissible x (us ++ [v]) := by
  induction us generalizing x with
  | nil => exact And.intro hv hf
  | cons u us ih =>
    obtain ⟨h1, h2⟩ := h
    exact And.intro h1 (ih h2 hv hf)

/-- Cost of a plan with one appended input. -/
theorem cost_snoc (x : X) (us : List U) (v : U) :
    P.cost x (us ++ [v]) =
      P.cost x us - P.Vf (P.final x us) + P.ℓ (P.final x us) v
        + P.Vf (P.f (P.final x us) v) := by
  induction us generalizing x with
  | nil =>
    show P.ℓ x v + P.Vf (P.f x v) = P.Vf x - P.Vf x + P.ℓ x v + P.Vf (P.f x v)
    ring
  | cons u us ih =>
    show P.ℓ x u + P.cost (P.f x u) (us ++ [v]) = _
    rw [ih, cost_cons, final_cons]
    ring

/-- With nonnegative stage and terminal cost, every plan has nonnegative cost. -/
theorem cost_nonneg (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x) (x : X) (us : List U) :
    0 ≤ P.cost x us := by
  induction us generalizing x with
  | nil => exact hV x
  | cons u us ih => exact add_nonneg (hℓ x u) (ih _)

/-- States that are reached by one admissible transition. -/
def Reach : Set X := {y | ∃ x u, (x, u) ∈ P.Z ∧ P.f x u = y}

/-- The final state of a nonempty admissible plan is reached by an admissible transition. -/
theorem final_mem_reach {x : X} {us : List U} (hne : us ≠ []) (h : P.Admissible x us) :
    P.final x us ∈ P.Reach := by
  induction us generalizing x with
  | nil => exact absurd rfl hne
  | cons u us ih =>
    obtain ⟨h1, h2⟩ := h
    cases us with
    | nil => exact ⟨x, u, h1, rfl⟩
    | cons u' us' => exact ih (List.cons_ne_nil u' us') h2

/-- States at which an admissible plan of length `N` exists. -/
def Feasible (N : ℕ) : Set X := {x | ∃ us : List U, us.length = N ∧ P.Admissible x us}

/-- Costs of the admissible plans of length `N` at `x`. -/
def costSet (N : ℕ) (x : X) : Set ℝ :=
  {c | ∃ us : List U, us.length = N ∧ P.Admissible x us ∧ P.cost x us = c}

/-- Optimal value at horizon `N`. It is the infimum of the cost over the admissible plans,
which is meaningful when `costSet N x` is nonempty and bounded below. -/
noncomputable def value (N : ℕ) (x : X) : ℝ := sInf (P.costSet N x)

theorem value_le_cost {N : ℕ} {x : X} {us : List U} (hb : BddBelow (P.costSet N x))
    (hlen : us.length = N) (h : P.Admissible x us) : P.value N x ≤ P.cost x us :=
  csInf_le hb ⟨us, hlen, h, rfl⟩

theorem bddBelow_costSet (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x) (N : ℕ) (x : X) :
    BddBelow (P.costSet N x) := by
  refine ⟨0, ?_⟩
  rintro c ⟨us, -, -, rfl⟩
  exact P.cost_nonneg hℓ hV x us

end Problem

end LeanMPC
