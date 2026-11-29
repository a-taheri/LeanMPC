import LeanMPC.Necessity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The shift property at horizon two does not imply it at horizon one

A system with the four states `0, 1, 2, 3`, one input and the transitions
`0 → 0`, `1 → 2`, `2 → 0`, `3 → 1`. Every transition is admissible, the terminal set is `{0, 1}`
and all costs are zero. The terminal state `1` is reached from `3`, and its only successor `2`
is not a terminal state. Hence the weak terminal condition fails, and with it the shift property
at horizon one. At horizon two the shift property holds, since the admissible input sequences
start in `0`, `1` or `2`, and the successors `0`, `2`, `0` of these states are feasible at
horizon two.

Thus the implication `shiftProperty_succ` cannot be reversed.
-/

namespace LeanMPC.Examples.HorizonGap

/-- The transition map. -/
def next : Fin 4 → Fin 4 := ![0, 2, 0, 1]

/-- The design. -/
def problem : Problem (Fin 4) Unit where
  f x _ := next x
  Z := Set.univ
  Xf := {x | x = 0 ∨ x = 1}
  ℓ _ _ := 0
  Vf _ := 0

theorem cost_eq_zero (x : Fin 4) (us : List Unit) : problem.cost x us = 0 := by
  induction us generalizing x with
  | nil => rfl
  | cons u us ih =>
    show (0 : ℝ) + problem.cost (problem.f x u) us = 0
    rw [ih, add_zero]

theorem mem_Xf (x : Fin 4) : x ∈ problem.Xf ↔ x = 0 ∨ x = 1 := Iff.rfl

/-- Terminal states after two transitions remain terminal after a third one. -/
theorem third_step (x : Fin 4) (h : next (next x) ∈ problem.Xf) :
    next (next (next x)) ∈ problem.Xf := by
  rw [mem_Xf] at h ⊢
  fin_cases x <;> simp [next] at h ⊢

/-- The shift property holds at horizon two. -/
theorem shiftProperty_two : problem.ShiftProperty 2 := by
  intro x a r hlen hadm δ hδ
  obtain ⟨a', rfl⟩ : ∃ a', r = [a'] := by
    simp only [List.length_cons] at hlen
    exact List.length_eq_one_iff.mp (by omega)
  obtain ⟨-, -, h3⟩ := hadm
  have h3' : next (next x) ∈ problem.Xf := h3
  refine ⟨[(), ()], rfl, And.intro (Set.mem_univ _) (And.intro (Set.mem_univ _) ?_), ?_⟩
  · exact third_step x h3'
  · rw [cost_eq_zero, cost_eq_zero]
    show (0 : ℝ) ≤ 0 - 0 + δ
    linarith

/-- The shift property fails at horizon one. -/
theorem not_shiftProperty_one : ¬ problem.ShiftProperty 1 := by
  intro h
  have hadm : problem.Admissible 3 [()] :=
    And.intro (Set.mem_univ _) (Or.inr (by simp [problem, next]))
  obtain ⟨ws, hlen, hws, -⟩ := h 3 () [] rfl hadm 1 one_pos
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hlen
  obtain ⟨-, hv⟩ := hws
  have hv' : next (next 3) ∈ problem.Xf := hv
  rw [mem_Xf] at hv'
  simp [next] at hv'

/-- The implication from horizon `N` to horizon `N + 1` cannot be reversed. -/
theorem horizon_gap : problem.ShiftProperty 2 ∧ ¬ problem.ShiftProperty 1 :=
  ⟨shiftProperty_two, not_shiftProperty_one⟩

end LeanMPC.Examples.HorizonGap
