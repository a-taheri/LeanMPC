module

public import LeanMPCTheorems.Terminal.ReachedN
public import LeanMPCTheorems.Terminal.Example1
public import LeanMPCTheorems.Controls

/-!
# Section 5: the exact condition at every horizon

Theorem 3, the examples of Section 5, and Example 1.

* Theorem 3(a): `MPC.shiftProp_iff_value_le` (for `N ≥ 1`, `S_N ⇔ V_N ≤ V_{N−1}` on `R`).
* Theorem 3(b): `MPC.value_succ_le_of_value_le`, `MPC.value_succ_le_of_shiftProp`
  (`V_N ≤ V_{N−1}` on `R` gives `V_{N+1} ≤ V_N` on `X`), and `MPC.shiftProp_mono`
  (`S_N ⇒ S_M` for `M ≥ N`).
* Theorem 3(c): `MPC.rung_zero_iff_wtc'` (`V_1 ≤ V_0` on `R_N` iff `WTC_N`), `MPC.shiftProp_of_wtc`,
  `MPC.value_one_le_iff_wtc` (`V_1 ≤ V_0` on `R` iff `WTC_1`),
  `MPC.wtc_one_iff_forall_shiftProp` (`WTC_1` iff `S_N` for every `N ≥ 1`),
  `MPC.value_mono_of_terminalLaw` and `MPC.value_le_Vf_of_terminalLaw` (a terminal law on `X_f`
  gives `V_{N+1} ≤ V_N` on `X` and `V_N ≤ V_f` on `X_f` for every `N`).
* The margin example `MPC.marginExample`: `WTC_1` and `S_N` for every `N ≥ 1`, but no terminal
  law at `0`.
* Strong feasibility: `MPC.strongFeasible_iff_reach` (strong feasibility at `N` iff
  `R ∩ X_{N−1} ⊆ X_N`) and `MPC.feasible_mono_iff_controlInvariant` (`X_N ⊆ X_{N+1}` for every
  `N` iff `X_f` is control invariant). The four-state system `MPC.fourState`: `S_2` holds, `S_1`
  fails and `V_2 ≤ V_1` fails on `X`.
* Example 1 with `X_f = [0,1]` (namespace `MPC.Example1`): the classical conditions fail
  (`f_one_notMem`, `classical_fails`); `WTC_N` holds for every `N ≥ 1` (`wtc_one`, `wtc_ge_one`,
  `wtcSetN_Icc`); the shift property holds at every horizon (`shiftProp_Icc`), with zero margin
  for `v = (u_1, …, u_{N−1}, 0)` (`shift_zero_margin`); `X_1 = [−1/2, 1/2]`,
  `X_2 = [−√(1/4 + 1/√2), √(1/4 + 1/√2)]`, `X_1 ⊆ X_2` (`feasible_one_eq`, `feasible_two_eq`,
  `feasible_one_subset_two`); and `3/4 ∈ X_2 \ X_1` with the plan `(1/4, (25/256)²)`
  (`three_quarters`).
-/

@[expose] public section

namespace MPC

namespace Problem

variable {X U : Type*} (P : Problem X U)

/-- The feasibility-only version of `P` has the reach sets of `P`. -/
theorem reach_feasibilityOnly (b : ℕ) : P.feasibilityOnly.reach b = P.reach b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    ext y
    show (∃ x ∈ P.feasibilityOnly.reach b, ∃ u, (x, u) ∈ P.Z ∧ P.f x u = y) ↔
      ∃ x ∈ P.reach b, ∃ u, (x, u) ∈ P.Z ∧ P.f x u = y
    rw [ih]

/-- The feasibility-only version of `P` has the admissible plans of `P`. -/
theorem admSet_feasibilityOnly (N : ℕ) (x : X) :
    P.feasibilityOnly.admSet N x = P.admSet N x :=
  Set.ext fun u => P.adm_feasibilityOnly N x u

/-- The feasibility-only version of `P` has the feasible sets of `P`. -/
theorem feasible_feasibilityOnly (N : ℕ) : P.feasibilityOnly.feasible N = P.feasible N := by
  ext x
  rw [mem_feasible_iff, mem_feasible_iff, admSet_feasibilityOnly]

end Problem

section EveryHorizon

variable {X U : Type*} (P : Problem X U)

/-- Theorem 3(a): for `N ≥ 1`, the shift property `S_N` holds iff `V_N(y) ≤ V_{N−1}(y)` for every
`y ∈ R`. -/
theorem shiftProp_iff_value_le (N : ℕ) [NeZero N] :
    P.ShiftProp N ↔ ∀ y ∈ P.R, P.value N y ≤ P.value (N - 1) y := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
  rw [Nat.add_sub_cancel]
  exact (rung_one_iff_shiftProp P M).symm

/-- Theorem 3(b): if `V_N(y) ≤ V_{N−1}(y)` for every `y ∈ R` (`N = M + 1 ≥ 1`), then
`V_{N+1}(x) ≤ V_N(x)` for every `x ∈ X`. -/
theorem value_succ_le_of_value_le (M : ℕ)
    (h : ∀ y ∈ P.R, P.value (M + 1) y ≤ P.value M y) (x : X) :
    P.value (M + 1 + 1) x ≤ P.value (M + 1) x := by
  have h' : P.Rung M (0 + 1) := h
  exact rung_shift P h' x (Set.mem_univ x)

/-- Theorem 3(b), with (a): for `N ≥ 1`, `S_N` implies `V_{N+1}(x) ≤ V_N(x)` for every `x ∈ X`.
(`S_N ⇒ S_M` for `M ≥ N` is `MPC.shiftProp_mono`.) -/
theorem value_succ_le_of_shiftProp (N : ℕ) [NeZero N] (h : P.ShiftProp N) (x : X) :
    P.value (N + 1) x ≤ P.value N x := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
  exact value_succ_le_of_value_le P M ((rung_one_iff_shiftProp P M).2 h) x

/-- Theorem 3(c): `V_1(y) ≤ V_0(y)` for every `y ∈ R` iff the weak terminal condition `WTC_1`
holds. -/
theorem value_one_le_iff_wtc : (∀ y ∈ P.R, P.value 1 y ≤ P.value 0 y) ↔ P.WTC 1 :=
  rung_zero_iff_wtc' P 1

/-- Theorem 3(c): the weak terminal condition `WTC_1` holds iff the shift property holds at every
horizon `N = M + 1 ≥ 1`. -/
theorem wtc_one_iff_forall_shiftProp : P.WTC 1 ↔ ∀ M : ℕ, P.ShiftProp (M + 1) := by
  constructor
  · intro h M
    exact shiftProp_mono P (show 1 ≤ M + 1 by omega) (shiftProp_of_wtc P h)
  · intro h
    exact (rung_zero_iff_wtc' P 1).1 ((rung_one_iff_shiftProp P 0).2 (h 0))

/-- Theorem 3(c): if some `κ_f` satisfies (3)–(5) on `X_f` (the classical terminal conditions), then
`V_{N+1}(x) ≤ V_N(x)` for every `N ∈ ℕ` and every `x ∈ X`. -/
theorem value_mono_of_terminalLaw {κf : X → U} (hκ : P.TerminalLaw κf P.Xf) (N : ℕ) (x : X) :
    P.value (N + 1) x ≤ P.value N x := by
  have hW : P.WTC 0 := wtc_of_terminalLaw P 0 ⟨κf, fun y hy => hκ y hy.1⟩
  have h00 : ((0 : ℕ), (0 : ℕ)) ∈ P.trueRungs := (rung_zero_iff_wtc P 0).2 hW
  have hNN : (N, N) ∈ P.trueRungs :=
    (trueRungs_isUpSet P).2 _ h00 (N, N) (show N ≤ N from le_rfl)
      ⟨Nat.zero_le N, Nat.zero_le N⟩
  exact (rung_diag_iff P N).1 hNN x

/-- Theorem 3(c): if some `κ_f` satisfies (3)–(5) on `X_f`, then `V_N(x) ≤ V_f(x)` for every `N ∈ ℕ`
and every `x ∈ X_f`. -/
theorem value_le_Vf_of_terminalLaw {κf : X → U} (hκ : P.TerminalLaw κf P.Xf) (N : ℕ) {x : X}
    (hx : x ∈ P.Xf) : P.value N x ≤ P.Vf x := by
  induction N with
  | zero => exact (P.value_zero_of_mem hx).le
  | succ N ih => exact (value_mono_of_terminalLaw P hκ N x).trans ih

/-- Strong feasibility at `N = M + 1` (the shift property for `ℓ = 0` and `V_f = 0`) holds iff
`R ∩ X_{N−1} ⊆ X_N`. -/
theorem strongFeasible_iff_reach (M : ℕ) :
    P.StrongFeasible (M + 1) ↔ P.R ∩ P.feasible M ⊆ P.feasible (M + 1) := by
  have h1 : P.StrongFeasible (M + 1) ↔ P.feasibilityOnly.Rung M 1 :=
    (rung_one_iff_shiftProp P.feasibilityOnly M).symm
  rw [h1, P.feasibilityOnly.rung_iff_of_isFeasibilityOnly P.feasibilityOnly_isFeasibilityOnly M 1,
    P.reach_feasibilityOnly 1, P.feasible_feasibilityOnly M, P.feasible_feasibilityOnly (M + 1)]
  exact ⟨fun h s hs => h s hs.1 hs.2, fun h s hs hsM => h ⟨hs, hsM⟩⟩

/-- `X_N ⊆ X_{N+1}` for every `N ∈ ℕ` iff `X_f` is control invariant: every `y ∈ X_f` has some
`v` with `(y,v) ∈ Z` and `f(y,v) ∈ X_f`. -/
theorem feasible_mono_iff_controlInvariant :
    (∀ N : ℕ, P.feasible N ⊆ P.feasible (N + 1)) ↔
      ∀ y ∈ P.Xf, ∃ v, (y, v) ∈ P.Z ∧ P.f y v ∈ P.Xf := by
  constructor
  · intro h y hy
    obtain ⟨v, hvZ, hv⟩ := (P.mem_feasible_succ_iff).1 (h 0 ((P.mem_feasible_zero).2 hy))
    exact ⟨v, hvZ, (P.mem_feasible_zero).1 hv⟩
  · intro h N
    induction N with
    | zero =>
      intro y hy
      obtain ⟨v, hvZ, hv⟩ := h y ((P.mem_feasible_zero).1 hy)
      exact (P.mem_feasible_succ_iff).2 ⟨v, hvZ, (P.mem_feasible_zero).2 hv⟩
    | succ N ih =>
      intro x hx
      obtain ⟨u, huZ, hu⟩ := (P.mem_feasible_succ_iff).1 hx
      exact (P.mem_feasible_succ_iff).2 ⟨u, huZ, ih hu⟩

end EveryHorizon

/-- The four-state system `Controls.C12.problem` (edges `0 → 0`, `1 → 2`, `2 → 0`, `3 → 1`,
`X_f = {0,1}`): `S_1` fails, `S_2` holds, and `V_2 ≤ V_1` fails on `X`. So `S_{N+1}` does not
imply `S_N`, and `R` cannot be replaced by `X` in Theorem 3(a). -/
theorem fourState :
    ¬ Controls.C12.problem.ShiftProp 1 ∧ Controls.C12.problem.ShiftProp 2 ∧
      ¬ ∀ x, Controls.C12.problem.value 2 x ≤ Controls.C12.problem.value 1 x := by
  refine ⟨fun h => ?_, ?_, fun h => ?_⟩
  · have h' := (Controls.C12.rung_iff 0 1).1 ((rung_one_iff_shiftProp Controls.C12.problem 0).2 h)
    omega
  · exact (rung_one_iff_shiftProp Controls.C12.problem 1).1
      ((Controls.C12.rung_iff 1 1).2 (by norm_num))
  · have h' := (Controls.C12.rung_iff 1 0).1 (fun s _ => h s)
    omega

/-- The margin example: `X = {0}` (`Fin 1`), `U = ℝ`, `f ≡ 0`, `Z = {(0,u) : u > 0}`,
`ℓ(0,u) = u`, `V_f = 0`, `X_f = X` (`GapExample.problem`). The weak terminal condition `WTC_1`
holds (with `v = δ/2`), hence the shift property holds at every horizon `N ≥ 1`; but no `κ_f`
satisfies (3) and (5) at `0`, since they require `0 < κ_f(0) ≤ 0`. -/
theorem marginExample :
    GapExample.problem.WTC 1 ∧ (∀ M : ℕ, GapExample.problem.ShiftProp (M + 1)) ∧
      ∀ κf : Fin 1 → ℝ, ¬ GapExample.problem.TerminalLawAt κf 0 := by
  have hW : GapExample.problem.WTC 1 := by
    intro y _ δ hδ
    refine ⟨δ / 2, ⟨Subsingleton.elim _ _, half_pos hδ⟩, Set.mem_univ _, ?_⟩
    show δ / 2 + 0 ≤ 0 + δ
    linarith
  refine ⟨hW, (wtc_one_iff_forall_shiftProp _).1 hW, fun κf h => ?_⟩
  obtain ⟨⟨-, hpos⟩, -, hle⟩ := h
  have hpos' : 0 < κf 0 := hpos
  have hle' : κf 0 + 0 ≤ 0 := hle
  linarith

namespace Example1

open Set

/-- Example 1, `X_f = [0,1]`: the classical conditions fail at `x = 1`, since every admissible
input `v` gives `f(1,v) ≤ −9/16`, so `f(1,v) ∉ X_f`. -/
theorem f_one_notMem (v : ℝ) (hv : (1, v) ∈ (problem.withTerminal (Icc 0 1)).Z) :
    (problem.withTerminal (Icc 0 1)).f 1 v ≤ -9 / 16 ∧
      (problem.withTerminal (Icc 0 1)).f 1 v ∉ Icc (0 : ℝ) 1 := by
  have hv' : 0 ≤ v ∧ v ≤ 1 / 4 := hv
  have h : (problem.withTerminal (Icc 0 1)).f 1 v ≤ -9 / 16 := by
    show -((1 : ℝ) ^ 2 - v) ^ 2 ≤ -9 / 16
    nlinarith [sq_nonneg (1 / 4 - v), hv'.1, hv'.2,
      mul_nonneg (sub_nonneg.2 hv'.2) (show (0 : ℝ) ≤ 7 / 4 - v by linarith)]
  refine ⟨h, fun hmem => ?_⟩
  have h0 : 0 ≤ (problem.withTerminal (Icc 0 1)).f 1 v := hmem.1
  linarith

/-- Example 1: no `κ_f` satisfies (3)–(5) on `X_f = [0,1]` (the classical terminal conditions fail
on `X_f`). -/
theorem classical_fails :
    ¬ ∃ κf : ℝ → ℝ, (problem.withTerminal (Icc 0 1)).TerminalLaw κf (Icc 0 1) := by
  rintro ⟨κf, hκ⟩
  obtain ⟨hZ, hXf, -⟩ := hκ 1 ⟨zero_le_one, le_rfl⟩
  exact (f_one_notMem (κf 1) hZ).2 hXf

/-- Example 1: the weak terminal condition `WTC_1` holds for `X_f = [0,1]`: `X_f ∩ R = {0}`, and
`v = 0` satisfies the condition at `0` for every `δ > 0`. -/
theorem wtc_one : (problem.withTerminal (Icc 0 1)).WTC 1 := by
  intro y hy δ hδ
  have hy0 : y = 0 := by
    have h : y ∈ Icc (0 : ℝ) 1 ∩ problem.R := by
      refine ⟨hy.1, ?_⟩
      have h2 := hy.2
      rw [problem.reach_withTerminal] at h2
      exact h2
    rw [reach_eq.2] at h
    exact h
  subst hy0
  refine ⟨0, (mem_Z _ _ _).2 ⟨le_rfl, by norm_num⟩, ?_, ?_⟩
  · show -((0 : ℝ) ^ 2 - 0) ^ 2 ∈ Icc (0 : ℝ) 1
    norm_num
  · show (0 : ℝ) ^ 2 + 0 ≤ 0 + δ
    have h0 : (0 : ℝ) ^ 2 + 0 = 0 := by norm_num
    linarith

/-- Example 1: `WTC_N` holds for `X_f = [0,1]` and every `N ≥ 1`. -/
theorem wtc_ge_one (N : ℕ) (hN : 1 ≤ N) : (problem.withTerminal (Icc 0 1)).WTC N :=
  wtc_mono _ hN wtc_one

/-- Example 1: the condition `WTC_N([0,1])` of `Terminal/ReachedN.lean` holds for every `N ≥ 1`
(`N = 1` is `WTC([0,1])`, `MPC.wtcSetN_one`). -/
theorem wtcSetN_Icc (N : ℕ) (hN : 1 ≤ N) : problem.WTCSetN N (Icc 0 1) :=
  (wtcSetN_iff_wtc problem N (Icc 0 1)).2 (wtc_ge_one N hN)

/-- Example 1: for `X_f = [0,1]`, the shift property holds at every horizon `N = M + 1 ≥ 1`. -/
theorem shiftProp_Icc (M : ℕ) : (problem.withTerminal (Icc 0 1)).ShiftProp (M + 1) :=
  (wtc_one_iff_forall_shiftProp _).1 wtc_one M

/-- Example 1, the shift property with zero margin: for `X_f = [0,1]`, `N = M + 1` and every
`u ∈ A_N(x)`, the terminal state is `φ_N(x,u) = 0`, and the plan `v = (u_1, …, u_{N−1}, 0)`
(the shifted plan with `κ_f ≡ 0`) lies in `A_N(f(x,u_0))` and has
`J_N(f(x,u_0),v) = J_N(x,u) − ℓ(x,u_0)`. -/
theorem shift_zero_margin (M : ℕ) (x : ℝ) (u : Fin (M + 1) → ℝ)
    (hu : u ∈ (problem.withTerminal (Icc 0 1)).admSet (M + 1) x) :
    (problem.withTerminal (Icc 0 1)).finalState (M + 1) x u = 0 ∧
      (problem.withTerminal (Icc 0 1)).shiftedPlan M (fun _ => 0) x u ∈
        (problem.withTerminal (Icc 0 1)).admSet (M + 1)
          ((problem.withTerminal (Icc 0 1)).f x (u 0)) ∧
      (problem.withTerminal (Icc 0 1)).cost (M + 1) ((problem.withTerminal (Icc 0 1)).f x (u 0))
          ((problem.withTerminal (Icc 0 1)).shiftedPlan M (fun _ => 0) x u) =
        (problem.withTerminal (Icc 0 1)).cost (M + 1) x u -
          (problem.withTerminal (Icc 0 1)).ℓ x (u 0) := by
  obtain ⟨hpre, hfin⟩ := (problem.mem_admSet_withTerminal (Icc 0 1)).1 hu
  have hreach : problem.finalState (M + 1) x u ∈ problem.R :=
    problem.reach_antitone (Nat.le_add_left 1 M) (problem.finalState_mem_reach hpre)
  have hy : problem.finalState (M + 1) x u = 0 := by
    have h : problem.finalState (M + 1) x u ∈ Icc (0 : ℝ) 1 ∩ problem.R := ⟨hfin, hreach⟩
    rw [reach_eq.2] at h
    exact h
  have hy' : (problem.withTerminal (Icc 0 1)).finalState (M + 1) x u = 0 := by
    rw [problem.finalState_withTerminal (Icc 0 1)]
    exact hy
  have hκ : (problem.withTerminal (Icc 0 1)).TerminalLawAt (fun _ => 0)
      ((problem.withTerminal (Icc 0 1)).finalState (M + 1) x u) := by
    rw [hy']
    refine ⟨(mem_Z _ _ _).2 ⟨le_rfl, by norm_num⟩, ?_, ?_⟩
    · show -((0 : ℝ) ^ 2 - 0) ^ 2 ∈ Icc (0 : ℝ) 1
      norm_num
    · show (0 : ℝ) ^ 2 + 0 ≤ 0
      norm_num
  obtain ⟨hmem, -⟩ :=
    (problem.withTerminal (Icc 0 1)).shiftedPlan_of_terminalLawAt M (fun _ => 0) x u hu hκ
  refine ⟨hy', hmem, ?_⟩
  rw [Problem.cost_shiftedPlan]
  simp only [ℓ_eq, Vf_eq]
  ring

/-- Example 1: `X_1 = [−1/2, 1/2]` for `X_f = [0,1]` (also in `MPC.Controls.C3_2`). -/
theorem feasible_one_eq :
    (problem.withTerminal (Icc 0 1)).feasible 1 = Icc (-1 / 2) (1 / 2) :=
  Controls.C3_2.2.2.2.2

/-- `√(1/2) = 1/√2`. -/
theorem sqrt_half : √(1 / 2 : ℝ) = 1 / √2 := by
  rw [one_div, one_div, Real.sqrt_inv]

/-- `q_2 = 1/4 + 1/√2`. -/
theorem q_two : q 2 = 1 / 4 + 1 / √2 := by
  have h4 : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  show q (1 + 1) = 1 / 4 + 1 / √2
  rw [q_succ, q_one, h4, sqrt_half]

/-- Example 1: `X_2 = [−√(1/4 + 1/√2), √(1/4 + 1/√2)]` for `X_f = [0,1]`. -/
theorem feasible_two_eq :
    (problem.withTerminal (Icc 0 1)).feasible 2 =
      Icc (-√(1 / 4 + 1 / √2)) (√(1 / 4 + 1 / √2)) := by
  rw [feasible_eq 2 (by norm_num), q_two]

/-- Example 1: `X_1 ⊆ X_2` for `X_f = [0,1]`, from Theorem 3(b): `S_1` gives `V_2 ≤ V_1`. -/
theorem feasible_one_subset_two :
    (problem.withTerminal (Icc 0 1)).feasible 1 ⊆ (problem.withTerminal (Icc 0 1)).feasible 2 :=
  fun x hx => (Problem.value_lt_top_iff _).1
    ((value_succ_le_of_shiftProp _ 1 (shiftProp_Icc 0) x).trans_lt
      ((Problem.value_lt_top_iff _).2 hx))

/-- Example 1: for `X_f = [0,1]`, `3/4 ∉ X_1`; the plan `(1/4, (25/256)²)` lies in `A_2(3/4)`,
with `f(3/4, 1/4) = −25/256` and `f(−25/256, (25/256)²) = 0`; hence `3/4 ∈ X_2`. -/
theorem three_quarters :
    (3 / 4 : ℝ) ∉ (problem.withTerminal (Icc 0 1)).feasible 1 ∧
      (Fin.cons (1 / 4 : ℝ) (Fin.cons ((25 / 256) ^ 2 : ℝ) Fin.elim0) : Fin 2 → ℝ) ∈
        (problem.withTerminal (Icc 0 1)).admSet 2 (3 / 4) ∧
      (problem.withTerminal (Icc 0 1)).f (3 / 4) (1 / 4) = -25 / 256 ∧
      (problem.withTerminal (Icc 0 1)).f (-25 / 256) ((25 / 256) ^ 2) = 0 ∧
      (3 / 4 : ℝ) ∈ (problem.withTerminal (Icc 0 1)).feasible 2 := by
  have hf1 : (problem.withTerminal (Icc 0 1)).f (3 / 4) (1 / 4) = -25 / 256 := by
    show -((3 / 4 : ℝ) ^ 2 - 1 / 4) ^ 2 = -25 / 256
    norm_num
  have hf2 : (problem.withTerminal (Icc 0 1)).f (-25 / 256) ((25 / 256) ^ 2) = 0 := by
    show -((-25 / 256 : ℝ) ^ 2 - (25 / 256) ^ 2) ^ 2 = 0
    norm_num
  have hadm : (Fin.cons (1 / 4 : ℝ) (Fin.cons ((25 / 256) ^ 2 : ℝ) Fin.elim0) : Fin 2 → ℝ) ∈
      (problem.withTerminal (Icc 0 1)).admSet 2 (3 / 4) := by
    refine ((problem.withTerminal (Icc 0 1)).cons_mem_admSet_iff (N := 1)).2
      ⟨(mem_Z _ _ _).2 ⟨by norm_num, le_rfl⟩, ?_⟩
    rw [hf1]
    refine ((problem.withTerminal (Icc 0 1)).cons_mem_admSet_iff (N := 0)).2
      ⟨(mem_Z _ _ _).2 ⟨by positivity, by norm_num⟩, ?_⟩
    rw [hf2]
    show (0 : ℝ) ∈ Icc (0 : ℝ) 1
    exact ⟨le_rfl, zero_le_one⟩
  refine ⟨?_, hadm, hf1, hf2, (Problem.mem_feasible_iff _).2 ⟨_, hadm⟩⟩
  rw [feasible_one_eq]
  norm_num

end Example1

end MPC
