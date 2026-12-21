module

public import LeanMPCTheorems.Terminal.Reached
public import LeanMPCTheorems.Committed
public import LeanMPCTheorems.Ladder.Onsets
public import LeanMPCTheorems.Terminal.Example1

/-!
# Worked examples

Each theorem `MPC.Controls.Cx_y` proves the values of a concrete system. `C1_2` is the
four-state digraph problem of Section 5, `C2_1` is `E1` with committed inputs (Section 4), and
`C3_2` is the system of Example 1.

The digraph of `C1_2` has vertex type `Fin 4` and an edge relation given by a `Finset`; its
feasible and reach sets are computed with `Digraph.iterF`/`Digraph.iterR` and checked by `decide`.
-/

@[expose] public section

namespace MPC.Controls

/-- Consequences of `𝒯 = ↑(0,k)` (`k ≥ 1`): `β_a = k − a`, `N_S = N_T = k`. -/
theorem profile_onsets_of_principal {X U : Type*} (P : Problem X U) {k : ℕ} (hk : 1 ≤ k)
    (h : P.trueRungs = principalUpSet (0, k)) :
    (∀ a : ℕ, P.profile a = ((k - a : ℕ) : ℕ∞)) ∧ P.onsetS = k ∧ P.onsetT = k :=
  ⟨fun a => by rw [profile_eq_profileOf_trueRungs, h, profileOf_principalUpSet],
    onsets_of_trueRungs_eq_principal P hk h⟩

/-! ### The four-state digraph problem of Section 5 -/

namespace C12

/-- The edges `E = {(0,0), (1,2), (2,0), (3,1)}` of the four-state problem. -/
def edges : Finset (Fin 4 × Fin 4) :=
  {(0, 0), (1, 2), (2, 0), (3, 1)}

/-- The edge relation of the four-state problem. -/
def E (x y : Fin 4) : Prop :=
  (x, y) ∈ edges

instance : DecidableRel E := fun x y => inferInstanceAs (Decidable ((x, y) ∈ edges))

/-- The four-state problem `P(V, E, T)` with `V = {0,1,2,3}` and `T = {0,1}`. -/
abbrev problem : Problem (Fin 4) (Fin 4) :=
  Digraph.problem (Fin 4) E {0, 1}

theorem feasible_zero : problem.feasible 0 = ↑({0, 1} : Finset (Fin 4)) := by
  rw [Digraph.feasible_zero]
  simp

theorem rung_iff (a b : ℕ) : problem.Rung a b ↔ 2 ≤ a + b :=
  Digraph.rung_iff_le_add E {0, 1} feasible_zero (K := 3) (by norm_num) (by decide) (by decide)
    (by decide) a b

end C12

/-- The four-state problem: `R = {0,1,2}`, `R_2 = {0,2}`, `X_1 = {0,2,3}`, `X_2 = {0,1,2}`;
`𝒯 = ↑(0,2)`; `β = (2,1,0,0,…)` (that is `β_a = 2 − a`); `N_S = N_T = 2`. -/
theorem C1_2 :
    C12.problem.R = {0, 1, 2} ∧ C12.problem.reach 2 = {0, 2} ∧
      C12.problem.feasible 1 = {0, 2, 3} ∧ C12.problem.feasible 2 = {0, 1, 2} ∧
      C12.problem.trueRungs = principalUpSet (0, 2) ∧
      (∀ a : ℕ, C12.problem.profile a = ((2 - a : ℕ) : ℕ∞)) ∧
      C12.problem.onsetS = 2 ∧ C12.problem.onsetT = 2 := by
  have hT := trueRungs_eq_principal_of C12.problem C12.rung_iff
  obtain ⟨hβ, hS, hN⟩ := profile_onsets_of_principal C12.problem (by norm_num) hT
  refine ⟨?_, ?_, ?_, ?_, hT, hβ, by exact_mod_cast hS, by exact_mod_cast hN⟩
  · rw [Problem.R, Digraph.reach_eq_iterR, show Digraph.iterR C12.E 1 = {0, 1, 2} by decide]
    simp
  · rw [Digraph.reach_eq_iterR, show Digraph.iterR C12.E 2 = {0, 2} by decide]
    simp
  · rw [Digraph.feasible_eq_iterF C12.E _ C12.feasible_zero,
      show Digraph.iterF C12.E {0, 1} 1 = {0, 2, 3} by decide]
    simp
  · rw [Digraph.feasible_eq_iterF C12.E _ C12.feasible_zero,
      show Digraph.iterF C12.E {0, 1} 2 = {0, 1, 2} by decide]
    simp

/-! ### `E1` with `N = 2` (Section 4) -/

/-- `E1` with `N = 2`: `Rep_1(2)` holds; `Rep_2(2)` fails; `W_2(c,(c,z)) = ∅`. -/
theorem C2_1 :
    E1.problem.Rep 2 1 ∧ ¬ E1.problem.Rep 2 2 ∧
      E1.problem.warmClass 2 2 E1.State.c ![E1.State.c, E1.State.z] = ∅ := by
  obtain ⟨hS, hT⟩ := E1.onsets
  refine ⟨(rep_one_iff E1.problem 2).2 ((shiftProp_iff_onsetS_le E1.problem 2).2 ?_),
    fun h => ?_, ?_⟩
  · rw [hS]
    exact_mod_cast le_rfl
  · have h2 := (wtc_iff_onsetT_le E1.problem 2 (by norm_num)).1 ((rep_full_iff E1.problem 2).1 h)
    rw [hT] at h2
    exact absurd h2 (by simp)
  · refine Set.eq_empty_iff_forall_notMem.2 fun q ⟨hq, hw⟩ => ?_
    have h0 := hw 0 (by norm_num) (by norm_num)
    change q 0 = E1.State.z at h0
    obtain ⟨-, h1, h2⟩ := hq
    have h1' : E1.E (q 0) (Fin.tail q 0) := h1
    have h2' : Fin.tail q 0 = E1.State.z := h2
    rw [h0, h2'] at h1'
    exact absurd h1' (by decide)

/-! ### The system of Example 1 -/

/-- The system of Example 1: `f(−1,0) = −1`; `f(−1,1/4) = −9/16`; `f(−9/16,1/4) = −289/65536`;
`f(−289/65536,(17/256)⁴) = 0`; `X_1 = [−1/2, 1/2]` for `P[[0,1]]`. -/
theorem C3_2 :
    Example1.problem.f (-1) 0 = -1 ∧ Example1.problem.f (-1) (1 / 4) = -9 / 16 ∧
      Example1.problem.f (-9 / 16) (1 / 4) = -289 / 65536 ∧
      Example1.problem.f (-289 / 65536) ((17 / 256) ^ 4) = 0 ∧
      (Example1.problem.withTerminal (Set.Icc 0 1)).feasible 1 = Set.Icc (-1 / 2) (1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show -((-1 : ℝ) ^ 2 - 0) ^ 2 = -1
    norm_num
  · show -((-1 : ℝ) ^ 2 - 1 / 4) ^ 2 = -9 / 16
    norm_num
  · show -((-9 / 16 : ℝ) ^ 2 - 1 / 4) ^ 2 = -289 / 65536
    norm_num
  · show -((-289 / 65536 : ℝ) ^ 2 - (17 / 256) ^ 4) ^ 2 = 0
    norm_num
  · rw [Example1.feasible_eq 1 le_rfl, Example1.q_one, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    congr 1
    norm_num

end MPC.Controls
