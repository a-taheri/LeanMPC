import LeanMPC.ClosedLoop

/-!
# The terminal conditions are necessary

`ShiftProperty N` is the inequality on which the closed-loop guarantees rest, stated without a
terminal control law: after the first input of an admissible plan of length `N`, an admissible
plan of length `N` exists whose cost is at most the cost of the plan minus the first stage cost,
up to every positive margin. `TerminalCondition` is the terminal condition in its weakest form:
it is required only at terminal states that are reached by an admissible transition, and the
decrease is required only up to every positive margin, hence no minimizer is assumed.

Main results:
* `shiftProperty_succ`: the shift property passes from horizon `N ≥ 1` to horizon `N + 1`,
* `shiftProperty_one_iff`: at horizon one it is equivalent to the terminal condition,
* `terminalCondition_iff_forall`: the terminal condition holds if and only if the shift property
  holds at every horizon,
* `TerminalLaw.terminalCondition`: a terminal control law implies the terminal condition,
* `stronglyFeasible_succ`, `stronglyFeasible_one_iff`, `invariantOnReach_iff_forall`: the same
  statements for feasibility alone.
-/

namespace LeanMPC

namespace Problem

variable {X U : Type*} (P : Problem X U)

/-- Shift property at horizon `N`. -/
def ShiftProperty (N : ℕ) : Prop :=
  ∀ (x : X) (a : U) (r : List U), (a :: r).length = N → P.Admissible x (a :: r) →
    ∀ δ : ℝ, 0 < δ → ∃ ws : List U, ws.length = N ∧ P.Admissible (P.f x a) ws ∧
      P.cost (P.f x a) ws ≤ P.cost x (a :: r) - P.ℓ x a + δ

/-- Terminal condition on the terminal states that are reached by an admissible transition. -/
def TerminalCondition : Prop :=
  ∀ y ∈ P.Xf, y ∈ P.Reach → ∀ δ : ℝ, 0 < δ →
    ∃ v : U, (y, v) ∈ P.Z ∧ P.f y v ∈ P.Xf ∧ P.ℓ y v + P.Vf (P.f y v) ≤ P.Vf y + δ

variable {P}

/-- The shift property passes to the next horizon. -/
theorem shiftProperty_succ {N : ℕ} (hN : 1 ≤ N) (h : P.ShiftProperty N) :
    P.ShiftProperty (N + 1) := by
  intro x a r hlen hadm δ hδ
  cases r with
  | nil =>
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  | cons a' r' =>
    obtain ⟨-, h2⟩ := hadm
    have hlen' : (a' :: r').length = N := by
      simp only [List.length_cons] at hlen ⊢
      omega
    obtain ⟨ws, hws, hadmws, hcost⟩ := h (P.f x a) a' r' hlen' h2 δ hδ
    obtain ⟨h21, -⟩ := h2
    refine ⟨a' :: ws, by simp [hws], And.intro h21 hadmws, ?_⟩
    simp only [cost_cons] at hcost ⊢
    linarith

/-- At horizon one, the shift property is the terminal condition. -/
theorem shiftProperty_one_iff : P.ShiftProperty 1 ↔ P.TerminalCondition := by
  constructor
  · rintro h y hy ⟨x, u, hxu, rfl⟩ δ hδ
    obtain ⟨ws, hlen, hadm, hcost⟩ := h x u [] rfl (And.intro hxu hy) δ hδ
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hlen
    obtain ⟨hv1, hv2⟩ := hadm
    refine ⟨v, hv1, hv2, ?_⟩
    simp only [cost_cons, cost_nil] at hcost
    linarith
  · intro h x a r hlen hadm δ hδ
    have hr : r = [] := by
      simp only [List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst hr
    obtain ⟨ha1, ha2⟩ := hadm
    obtain ⟨v, hv1, hv2, hv3⟩ := h (P.f x a) ha2 ⟨x, a, ha1, rfl⟩ δ hδ
    refine ⟨[v], rfl, And.intro hv1 hv2, ?_⟩
    simp only [cost_cons, cost_nil]
    linarith

/-- The terminal condition holds if and only if the shift property holds at every horizon. -/
theorem terminalCondition_iff_forall :
    P.TerminalCondition ↔ ∀ N : ℕ, 1 ≤ N → P.ShiftProperty N := by
  constructor
  · intro h N hN
    induction N, hN using Nat.le_induction with
    | base => exact shiftProperty_one_iff.mpr h
    | succ N hN ih => exact shiftProperty_succ hN ih
  · intro h
    exact shiftProperty_one_iff.mp (h 1 le_rfl)

/-- Under the shift property, the optimal value at the successor state is at most the cost of
the input sequence minus the first stage cost, for every admissible input sequence. This is the
conclusion of `value_next_le` without a terminal control law. -/
theorem ShiftProperty.value_next_le {N : ℕ} (h : P.ShiftProperty N) {x : X} {a : U}
    {r : List U} (hlen : (a :: r).length = N) (hadm : P.Admissible x (a :: r))
    (hb : BddBelow (P.costSet N (P.f x a))) :
    P.value N (P.f x a) ≤ P.cost x (a :: r) - P.ℓ x a := by
  refine le_of_forall_pos_le_add (fun δ hδ => ?_)
  obtain ⟨ws, hws, hadmws, hcost⟩ := h x a r hlen hadm δ hδ
  exact (P.value_le_cost hb hws hadmws).trans hcost

/-- A terminal control law implies the terminal condition. -/
theorem TerminalLaw.terminalCondition {κ : X → U} (hκ : P.TerminalLaw κ) :
    P.TerminalCondition := by
  intro y hy _ δ hδ
  have := hκ.decrease y hy
  exact ⟨κ y, hκ.admissible y hy, hκ.invariant y hy, by linarith⟩

/-! ### Feasibility alone -/

variable (P)

/-- Recursive feasibility under every admissible plan at horizon `N`: the successor state under
the first input of every admissible plan of length `N` is feasible at horizon `N`. -/
def StronglyFeasible (N : ℕ) : Prop :=
  ∀ (x : X) (a : U) (r : List U), (a :: r).length = N → P.Admissible x (a :: r) →
    P.f x a ∈ P.Feasible N

/-- Every terminal state that is reached by an admissible transition has an admissible input
that keeps it in the terminal set. -/
def InvariantOnReach : Prop :=
  ∀ y ∈ P.Xf, y ∈ P.Reach → ∃ v : U, (y, v) ∈ P.Z ∧ P.f y v ∈ P.Xf

variable {P}

theorem ShiftProperty.stronglyFeasible {N : ℕ} (h : P.ShiftProperty N) :
    P.StronglyFeasible N := by
  intro x a r hlen hadm
  obtain ⟨ws, hws, hadmws, -⟩ := h x a r hlen hadm 1 one_pos
  exact ⟨ws, hws, hadmws⟩

theorem stronglyFeasible_succ {N : ℕ} (hN : 1 ≤ N) (h : P.StronglyFeasible N) :
    P.StronglyFeasible (N + 1) := by
  intro x a r hlen hadm
  cases r with
  | nil =>
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  | cons a' r' =>
    obtain ⟨-, h2⟩ := hadm
    have hlen' : (a' :: r').length = N := by
      simp only [List.length_cons] at hlen ⊢
      omega
    obtain ⟨ws, hws, hadmws⟩ := h (P.f x a) a' r' hlen' h2
    obtain ⟨h21, -⟩ := h2
    exact ⟨a' :: ws, by simp [hws], And.intro h21 hadmws⟩

theorem stronglyFeasible_one_iff : P.StronglyFeasible 1 ↔ P.InvariantOnReach := by
  constructor
  · rintro h y hy ⟨x, u, hxu, rfl⟩
    obtain ⟨ws, hlen, hadm⟩ := h x u [] rfl (And.intro hxu hy)
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hlen
    obtain ⟨hv1, hv2⟩ := hadm
    exact ⟨v, hv1, hv2⟩
  · intro h x a r hlen hadm
    have hr : r = [] := by
      simp only [List.length_cons] at hlen
      exact List.length_eq_zero_iff.mp (by omega)
    subst hr
    obtain ⟨ha1, ha2⟩ := hadm
    obtain ⟨v, hv1, hv2⟩ := h (P.f x a) ha2 ⟨x, a, ha1, rfl⟩
    exact ⟨[v], rfl, And.intro hv1 hv2⟩

/-- Recursive feasibility under every admissible plan holds at every horizon if and only if the
reached part of the terminal set is invariant under admissible inputs. -/
theorem invariantOnReach_iff_forall :
    P.InvariantOnReach ↔ ∀ N : ℕ, 1 ≤ N → P.StronglyFeasible N := by
  constructor
  · intro h N hN
    induction N, hN using Nat.le_induction with
    | base => exact stronglyFeasible_one_iff.mpr h
    | succ N hN ih => exact stronglyFeasible_succ hN ih
  · intro h
    exact stronglyFeasible_one_iff.mp (h 1 le_rfl)

end Problem

end LeanMPC
