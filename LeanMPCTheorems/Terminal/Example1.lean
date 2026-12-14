module

public import LeanMPCTheorems.Terminal.Reached
public import LeanMPCTheorems.Ladder.Onsets
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The system of Example 1

`X = U = ℝ`, `Z = { (x,u) : 0 ≤ u ≤ 1/4 }`, `f(x,u) = −(x² − u)²`, `ℓ(x,u) = u²`, `V_f ≡ 0`.
`P[S]` is `problem.withTerminal S`; the terminal set of `problem` itself is `Set.univ` and
plays no role. Example 1 is `P[[0,1]]`, stated with `U = ℝ` and the input constraint in `Z`,
which gives the same admissible transitions; its statements are proved in
`LeanMPCTheorems/EveryHorizon.lean`.

* `P[[0,1]]`: `reach_eq` (`R = (−∞,0]`), `feasible_eq`, `q_strictMono`, `q_tendsto`,
  `iUnion_feasible`, `closedLoop`;
* `P[ℝ]`: `classical`, `zero_unique_optimal`.

The sequence `q_N` (`N ≥ 1`) is the function `q : ℕ → ℝ` with `q 0 = 0` and
`q (N+1) = 1/4 + √√(q N)`, so that `q 1 = 1/4` (`q_one`) and `q_{N+1} = 1/4 + q_N^{1/4}`.
Its limit `q_∞` is `qInf := ⨆ N, q N`.
-/

@[expose] public section

namespace MPC

namespace Example1

open Set Filter Topology

/-- The system of Example 1 (terminal set `Set.univ`; `P[S]` is `withTerminal S`). -/
noncomputable def problem : Problem ℝ ℝ where
  f x u := -(x ^ 2 - u) ^ 2
  Z := {p | 0 ≤ p.2 ∧ p.2 ≤ 1 / 4}
  ℓ _ u := u ^ 2
  Vf _ := 0
  Xf := Set.univ

section Fields

variable (S : Set ℝ) (x u : ℝ)

@[simp] theorem mem_Z : (x, u) ∈ (problem.withTerminal S).Z ↔ 0 ≤ u ∧ u ≤ 1 / 4 := Iff.rfl

@[simp] theorem f_eq : (problem.withTerminal S).f x u = -(x ^ 2 - u) ^ 2 := rfl

@[simp] theorem ℓ_eq : (problem.withTerminal S).ℓ x u = u ^ 2 := rfl

@[simp] theorem Vf_eq : (problem.withTerminal S).Vf x = 0 := rfl

@[simp] theorem Xf_eq : (problem.withTerminal S).Xf = S := rfl

end Fields

/-! ### The sequence `q_N` -/

/-- `q 0 = 0` and `q (N+1) = 1/4 + √√(q N)`; so `q_1 = 1/4` and `q_{N+1} = 1/4 + q_N^{1/4}`. -/
noncomputable def q : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 / 4 + √(√(q n))

theorem q_zero : q 0 = 0 := rfl

theorem q_succ (n : ℕ) : q (n + 1) = 1 / 4 + √(√(q n)) := rfl

theorem q_one : q 1 = 1 / 4 := by
  rw [q_succ, q_zero, Real.sqrt_zero, Real.sqrt_zero, add_zero]

theorem q_nonneg : ∀ n, 0 ≤ q n
  | 0 => le_rfl
  | n + 1 => by rw [q_succ]; positivity

theorem q_lt_succ : ∀ n, q n < q (n + 1)
  | 0 => by rw [q_one, q_zero]; norm_num
  | n + 1 => by
    have h1 := Real.sqrt_lt_sqrt (q_nonneg n) (q_lt_succ n)
    have h2 := Real.sqrt_lt_sqrt (Real.sqrt_nonneg _) h1
    calc q (n + 1) = 1 / 4 + √(√(q n)) := rfl
      _ < 1 / 4 + √(√(q (n + 1))) := by linarith
      _ = q (n + 1 + 1) := rfl

theorem q_le_two : ∀ n, q n ≤ 2
  | 0 => by rw [q_zero]; norm_num
  | n + 1 => by
    have h := q_le_two n
    have h1 : √(q n) ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
    have h2 : √(√(q n)) ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
    rw [q_succ]
    linarith

theorem q_bdd : BddAbove (range q) :=
  ⟨2, by rintro _ ⟨n, rfl⟩; exact q_le_two n⟩

/-- `q_∞ = sup_N q_N`. -/
noncomputable def qInf : ℝ :=
  ⨆ n, q n

theorem q_le_qInf (n : ℕ) : q n ≤ qInf :=
  le_ciSup q_bdd n

theorem q_lt_qInf (n : ℕ) : q n < qInf :=
  (q_lt_succ n).trans_le (q_le_qInf _)

theorem qInf_pos : 0 < qInf := by
  have h := q_le_qInf 1
  rw [q_one] at h
  linarith

theorem tendsto_q : Tendsto q atTop (𝓝 qInf) :=
  tendsto_atTop_ciSup (strictMono_nat_of_lt_succ q_lt_succ).monotone q_bdd

theorem qInf_fixed : qInf = 1 / 4 + √(√qInf) := by
  have hc : Continuous fun r : ℝ => 1 / 4 + √(√r) :=
    continuous_const.add (Real.continuous_sqrt.comp Real.continuous_sqrt)
  have h1 : Tendsto (fun n => q (n + 1)) atTop (𝓝 qInf) :=
    (tendsto_add_atTop_iff_nat 1).2 tendsto_q
  have h2 : Tendsto (fun n => q (n + 1)) atTop (𝓝 (1 / 4 + √(√qInf))) :=
    ((hc.tendsto qInf).comp tendsto_q).congr fun n => (q_succ n).symm
  exact tendsto_nhds_unique h1 h2

theorem fourth_root_pow {r : ℝ} (hr : 0 ≤ r) : (√(√r)) ^ 4 = r := by
  have h : (√(√r)) ^ 4 = ((√(√r)) ^ 2) ^ 2 := by ring
  rw [h, Real.sq_sqrt (Real.sqrt_nonneg r), Real.sq_sqrt hr]

/-- For a positive solution `r` of `r = 1/4 + r^{1/4}`, `s = r^{1/4}` satisfies `s⁴ = s + 1/4`
and `s³ > 1`. -/
theorem root_aux {r : ℝ} (hr : 0 < r) (h : r = 1 / 4 + √(√r)) :
    (√(√r)) ^ 4 = √(√r) + 1 / 4 ∧ 1 < (√(√r)) ^ 3 := by
  have h4r := fourth_root_pow hr.le
  have hs0 : 0 ≤ √(√r) := Real.sqrt_nonneg _
  generalize √(√r) = s at h4r hs0 h ⊢
  have h4 : s ^ 4 = s + 1 / 4 := by linarith
  refine ⟨h4, ?_⟩
  by_contra hle
  have hle' : s ^ 3 ≤ 1 := not_lt.1 hle
  have := mul_le_mul_of_nonneg_left hle' hs0
  nlinarith

theorem fixed_unique {r : ℝ} (hr : 0 < r) (h : r = 1 / 4 + √(√r)) : r = qInf := by
  obtain ⟨hs4, hs3⟩ := root_aux hr h
  obtain ⟨ht4, -⟩ := root_aux qInf_pos qInf_fixed
  have hs0 := Real.sqrt_nonneg (√r)
  have ht0 := Real.sqrt_nonneg (√qInf)
  have hst : √(√r) = √(√qInf) := by
    generalize √(√r) = s at hs4 hs3 hs0
    generalize √(√qInf) = t at ht4 ht0
    have key : (s - t) * (s ^ 3 + s ^ 2 * t + s * t ^ 2 + t ^ 3 - 1) = 0 := by
      linear_combination hs4 - ht4
    rcases mul_eq_zero.1 key with h' | h'
    · linarith
    · nlinarith [mul_nonneg (sq_nonneg s) ht0, mul_nonneg hs0 (sq_nonneg t), pow_nonneg ht0 3]
  calc r = (√(√r)) ^ 4 := (fourth_root_pow hr.le).symm
    _ = (√(√qInf)) ^ 4 := by rw [hst]
    _ = qInf := fourth_root_pow qInf_pos.le

/-! ### Reach set and feasible sets -/

/-- Example 1: `R = (−∞,0]`, so for `S = [0,1]`, `S ∩ R = {0}`. -/
theorem reach_eq : problem.R = Iic 0 ∧ Icc 0 1 ∩ problem.R = {0} := by
  have hR : problem.R = Iic 0 := by
    ext y
    show (∃ x ∈ problem.reach 0, ∃ u, (x, u) ∈ problem.Z ∧ problem.f x u = y) ↔ y ≤ 0
    constructor
    · rintro ⟨x, -, u, -, rfl⟩
      show -(x ^ 2 - u) ^ 2 ≤ 0
      nlinarith [sq_nonneg (x ^ 2 - u)]
    · intro hy
      refine ⟨√(√(-y)), Set.mem_univ _, 0, ⟨le_rfl, by norm_num⟩, ?_⟩
      show -((√(√(-y))) ^ 2 - 0) ^ 2 = y
      rw [Real.sq_sqrt (Real.sqrt_nonneg _), sub_zero, Real.sq_sqrt (by linarith)]
      ring
  refine ⟨hR, ?_⟩
  rw [hR]
  ext y
  simp only [mem_inter_iff, mem_Icc, mem_Iic, mem_singleton_iff]
  constructor
  · rintro ⟨⟨h0, -⟩, h1⟩
    linarith
  · rintro rfl
    norm_num

theorem fourth_le_iff {t r : ℝ} (hr : 0 ≤ r) : (t ^ 2) ^ 2 ≤ r ↔ |t| ≤ √(√r) := by
  rw [Real.le_sqrt (abs_nonneg t) (Real.sqrt_nonneg r), Real.le_sqrt (by positivity) hr, sq_abs]

theorem exists_input_iff {y r : ℝ} (hy : 0 ≤ y) (hr : 0 ≤ r) :
    (∃ u : ℝ, (0 ≤ u ∧ u ≤ 1 / 4) ∧ |y - u| ≤ r) ↔ y ≤ 1 / 4 + r := by
  constructor
  · rintro ⟨u, ⟨-, hu⟩, h⟩
    have := (abs_le.1 h).2
    linarith
  · intro h
    rcases le_total y (1 / 4) with hy4 | hy4
    · exact ⟨y, ⟨hy, hy4⟩, by simp [hr]⟩
    · exact ⟨1 / 4, ⟨by norm_num, le_rfl⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- For `P[[0,1]]` and `N ≥ 1`: `x ∈ X_N ⇔ x² ≤ q_N`. -/
theorem mem_feasible_iff_sq (N : ℕ) (x : ℝ) :
    x ∈ (problem.withTerminal (Icc 0 1)).feasible (N + 1) ↔ x ^ 2 ≤ q (N + 1) := by
  induction N generalizing x with
  | zero =>
    rw [Problem.mem_feasible_succ_iff, q_one]
    simp only [Problem.mem_feasible_zero, mem_Z, f_eq, Xf_eq, mem_Icc]
    constructor
    · rintro ⟨u, ⟨-, hu1⟩, hf0, -⟩
      have h : (x ^ 2 - u) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      have := pow_eq_zero_iff two_ne_zero |>.1 h
      linarith
    · intro hx
      exact ⟨x ^ 2, ⟨sq_nonneg x, hx⟩, by norm_num, by norm_num⟩
  | succ N ih =>
    rw [Problem.mem_feasible_succ_iff, q_succ]
    simp only [mem_Z, f_eq, ih, neg_sq, fourth_le_iff (q_nonneg _)]
    exact exists_input_iff (sq_nonneg x) (Real.sqrt_nonneg _)

/-- For `P[[0,1]]` and every `N ≥ 1`, `X_N = [−√q_N, √q_N]`. -/
theorem feasible_eq : ∀ N : ℕ, 1 ≤ N →
    (problem.withTerminal (Icc 0 1)).feasible N = Icc (-√(q N)) (√(q N)) := by
  intro N hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  ext x
  rw [mem_feasible_iff_sq, mem_Icc, Real.sq_le (q_nonneg _)]

/-- The sequence `(q_N)` is strictly increasing. -/
theorem q_strictMono : StrictMono q :=
  strictMono_nat_of_lt_succ q_lt_succ

/-- `q_N` converges to the unique positive solution `q_∞` of
`q = 1/4 + q^{1/4}`. -/
theorem q_tendsto :
    (0 < qInf ∧ qInf = 1 / 4 + √(√qInf) ∧ ∀ r : ℝ, 0 < r → r = 1 / 4 + √(√r) → r = qInf) ∧
      Tendsto q atTop (𝓝 qInf) :=
  ⟨⟨qInf_pos, qInf_fixed, fun _ hr h => fixed_unique hr h⟩, tendsto_q⟩

/-- `⋃_{N≥1} X_N = (−√q_∞, √q_∞)` for `P[[0,1]]`. -/
theorem iUnion_feasible :
    ⋃ (N : ℕ) (_ : 1 ≤ N), (problem.withTerminal (Icc 0 1)).feasible N =
      Ioo (-√qInf) (√qInf) := by
  ext x
  rw [mem_Ioo, ← Real.sq_lt]
  simp only [mem_iUnion]
  constructor
  · rintro ⟨N, hN, hx⟩
    rw [feasible_eq N hN, mem_Icc, ← Real.sq_le (q_nonneg N)] at hx
    exact hx.trans_lt (q_lt_qInf N)
  · intro hx
    obtain ⟨n, hn⟩ := (lt_ciSup_iff q_bdd).1 hx
    refine ⟨n + 1, by omega, ?_⟩
    rw [feasible_eq _ (by omega), mem_Icc, ← Real.sq_le (q_nonneg _)]
    exact hn.le.trans (q_lt_succ n).le

/-! ### The terminal set `ℝ` -/

/-- `CL(ℝ)` holds, with `κ_f ≡ 0` (a terminal law on `ℝ` for `P[ℝ]`), and
`W* = C* = ℝ`. -/
theorem classical :
    problem.CL univ ∧ (problem.withTerminal univ).TerminalLaw (fun _ => 0) univ ∧
      problem.wStar = univ ∧ problem.cStar = univ := by
  have hCL : problem.CL univ := fun y _ =>
    ⟨0, ⟨le_rfl, by norm_num⟩, mem_univ _, by show (0 : ℝ) ^ 2 + 0 ≤ 0; norm_num⟩
  refine ⟨hCL, fun y _ => ⟨⟨le_rfl, by norm_num⟩, mem_univ _, by simp⟩, ?_, ?_⟩
  · exact eq_univ_of_univ_subset (subset_sUnion_of_mem (cl_imp_wtc problem univ hCL))
  · exact eq_univ_of_univ_subset (subset_sUnion_of_mem hCL)

theorem cost_eq_sum (S : Set ℝ) (N : ℕ) :
    ∀ (x : ℝ) (u : Fin N → ℝ), (problem.withTerminal S).cost N x u = ∑ i, u i ^ 2 := by
  induction N with
  | zero =>
    intro x u
    show (0 : ℝ) = _
    simp
  | succ N ih =>
    intro x u
    show u 0 ^ 2 + (problem.withTerminal S).cost N _ (Fin.tail u) = _
    rw [ih, Fin.sum_univ_succ]
    rfl

theorem zero_mem_admSet_univ (N : ℕ) (x : ℝ) :
    (0 : Fin N → ℝ) ∈ (problem.withTerminal univ).admSet N x := by
  induction N generalizing x with
  | zero => exact mem_univ x
  | succ N ih => exact ⟨⟨le_rfl, by norm_num⟩, ih _⟩

/-- For `P[ℝ]` and every `N ≥ 1`: `X_N = ℝ`, `V_N ≡ 0`, and for every `x` the
zero plan is the unique `u ∈ A_N(x)` with `J_N(x,u) = V_N(x)`. -/
theorem zero_unique_optimal : ∀ N : ℕ, 1 ≤ N →
    (problem.withTerminal univ).feasible N = univ ∧
      (∀ x, (problem.withTerminal univ).value N x = 0) ∧
      ∀ x, (0 : Fin N → ℝ) ∈ (problem.withTerminal univ).admSet N x ∧
        ((problem.withTerminal univ).cost N x 0 : EReal) = (problem.withTerminal univ).value N x ∧
        ∀ u ∈ (problem.withTerminal univ).admSet N x,
          ((problem.withTerminal univ).cost N x u : EReal) =
            (problem.withTerminal univ).value N x → u = 0 := by
  intro N _
  have hcost0 : ∀ x, (problem.withTerminal univ).cost N x 0 = 0 := fun x => by
    rw [cost_eq_sum]
    simp
  have hval : ∀ x, (problem.withTerminal univ).value N x = 0 := fun x => by
    refine le_antisymm ?_ ?_
    · refine ((problem.withTerminal univ).value_le_cost (zero_mem_admSet_univ N x)).trans ?_
      rw [hcost0]
      rfl
    · refine (problem.withTerminal univ).le_value_iff.2 fun u _ => ?_
      rw [cost_eq_sum]
      exact EReal.coe_nonneg.2 (Finset.sum_nonneg fun i _ => sq_nonneg (u i))
  refine ⟨eq_univ_of_forall fun x =>
      Problem.mem_feasible_iff _ |>.2 ⟨0, zero_mem_admSet_univ N x⟩, hval, fun x =>
    ⟨zero_mem_admSet_univ N x, by rw [hcost0, hval]; rfl, fun u _ hu => ?_⟩⟩
  rw [hval, cost_eq_sum, EReal.coe_eq_zero] at hu
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (u j)).1 hu i (Finset.mem_univ i)
  exact pow_eq_zero_iff two_ne_zero |>.1 this

/-! ### A closed-loop sequence -/

/-- `p_N = (0, …, 0, 1/4, 1/4, (17/256)⁴)` with `N − 3` leading zeros. -/
noncomputable def pPlan (N : ℕ) : Fin N → ℝ := fun i =>
  if i.val + 3 < N then 0 else if i.val + 1 < N then 1 / 4 else (17 / 256) ^ 4

/-- The input sequence `n` zeros, `1/4`, `1/4`, `(17/256)⁴`, then zeros. -/
noncomputable def seq (n j : ℕ) : ℝ :=
  if j < n then 0 else if j < n + 2 then 1 / 4 else if j = n + 2 then (17 / 256) ^ 4 else 0

theorem seq_succ (n j : ℕ) : seq (n + 1) (j + 1) = seq n j := by
  unfold seq
  split_ifs <;> first | rfl | (exfalso; omega)

theorem seq_succ_zero (n : ℕ) : seq (n + 1) 0 = 0 := by
  simp [seq]

theorem seq_end (n : ℕ) : seq n (n + 3) = 0 := by
  unfold seq
  split_ifs <;> first | rfl | (exfalso; omega)

theorem pPlan_eq (m : ℕ) : pPlan (m + 3 + 1) = fun i : Fin (m + 3 + 1) => seq (m + 1) i := by
  funext i
  have := i.isLt
  unfold pPlan seq
  split_ifs <;> first | rfl | (exfalso; omega)

theorem adm_succ_of {S : Set ℝ} {N : ℕ} {x a : ℝ} {u : Fin (N + 1) → ℝ} {v : Fin N → ℝ}
    (h0 : u 0 = a) (ht : Fin.tail u = v) :
    (problem.withTerminal S).Adm (N + 1) x u ↔
      (0 ≤ a ∧ a ≤ 1 / 4) ∧ (problem.withTerminal S).Adm N (-(x ^ 2 - a) ^ 2) v := by
  subst h0 ht
  rfl

theorem adm_zeros (k : ℕ) (s : ℕ → ℝ) (hs : ∀ j, s j = 0) :
    (problem.withTerminal (Icc 0 1)).Adm k 0 (fun i => s i) := by
  induction k generalizing s with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ k ih =>
    rw [adm_succ_of (a := 0) (v := fun i => s (i.val + 1)) (by exact hs 0) rfl]
    refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
    rw [show -((0 : ℝ) ^ 2 - 0) ^ 2 = 0 by norm_num]
    exact ih (fun j => s (j + 1)) fun j => hs _

theorem adm_seq_zero (k : ℕ) :
    (problem.withTerminal (Icc 0 1)).Adm (0 + 3 + k) (-1) (fun i => seq 0 i) := by
  rw [show 0 + 3 + k = k + 2 + 1 by omega]
  rw [adm_succ_of (a := 1 / 4) (v := fun i => seq 0 (i.val + 1)) (by simp [seq]) rfl]
  refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
  rw [adm_succ_of (a := 1 / 4) (v := fun i => seq 0 (i.val + 1 + 1)) (by simp [seq]) rfl]
  refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
  rw [adm_succ_of (a := (17 / 256) ^ 4) (v := fun i => seq 0 (i.val + 1 + 1 + 1))
    (by simp [seq]) rfl]
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  rw [show -((-(((-1 : ℝ)) ^ 2 - 1 / 4) ^ 2) ^ 2 - 1 / 4) ^ 2 = -289 / 65536 by norm_num,
    show -((-289 / 65536 : ℝ) ^ 2 - (17 / 256) ^ 4) ^ 2 = 0 by norm_num]
  exact adm_zeros k (fun j => seq 0 (j + 1 + 1 + 1)) fun j => by unfold seq; split_ifs <;> first | rfl | (exfalso; omega)

theorem adm_seq (n k : ℕ) :
    (problem.withTerminal (Icc 0 1)).Adm (n + 3 + k) (-1) (fun i => seq n i) := by
  induction n with
  | zero => exact adm_seq_zero k
  | succ n ih =>
    rw [show n + 1 + 3 + k = n + 3 + k + 1 by omega]
    rw [adm_succ_of (a := 0) (v := fun i => seq n i) (by exact seq_succ_zero n)
      (by funext i; exact seq_succ n i)]
    refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
    rw [show -((-1 : ℝ) ^ 2 - 0) ^ 2 = -1 by norm_num]
    exact ih

theorem shiftedPlan_pPlan (m : ℕ) (y : ℝ) :
    (problem.withTerminal (Icc 0 1)).shiftedPlan (m + 3) (fun _ => 0) y (pPlan (m + 3 + 1)) =
      fun i : Fin (m + 3 + 1) => seq m i := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Problem.shiftedPlan_last, Fin.val_last, seq_end]
  · rw [Problem.shiftedPlan_castSucc, pPlan_eq, Fin.val_castSucc]
    exact seq_succ m j

/-- For `P[[0,1]]`, `κ_f ≡ 0` and `N = M + 1 ≥ 4`, sequences with `x_k = −1` and
`u_k = p_N` for all `k` form a closed-loop sequence; moreover
`J_N(x_{k+1},u_{k+1}) = J_N(x_{k+1},u_k⁺)` and `ℓ(x_k,u_k 0) = 0` for every `k`. -/
theorem closedLoop (M : ℕ) (hM : 3 ≤ M) (x : ℕ → ℝ) (u : ℕ → Fin (M + 1) → ℝ)
    (hx : ∀ k, x k = -1) (hu : ∀ k, u k = pPlan (M + 1)) :
    (problem.withTerminal (Icc 0 1)).IsClosedLoop M (fun _ => 0) x u ∧
      ∀ k : ℕ,
        (problem.withTerminal (Icc 0 1)).cost (M + 1) (x (k + 1)) (u (k + 1)) =
          (problem.withTerminal (Icc 0 1)).cost (M + 1) (x (k + 1))
            ((problem.withTerminal (Icc 0 1)).shiftedPlan M (fun _ => 0) (x k) (u k)) ∧
        (problem.withTerminal (Icc 0 1)).ℓ (x k) (u k 0) = 0 := by
  obtain rfl : x = fun _ => -1 := funext hx
  obtain rfl : u = fun _ => pPlan (M + 1) := funext hu
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 3 := ⟨M - 3, by omega⟩
  have hp0 : pPlan (m + 3 + 1) 0 = 0 := by rw [pPlan_eq]; exact seq_succ_zero m
  have hcost : (problem.withTerminal (Icc 0 1)).cost (m + 3 + 1) (-1) (pPlan (m + 3 + 1)) =
      (problem.withTerminal (Icc 0 1)).cost (m + 3 + 1) (-1)
        ((problem.withTerminal (Icc 0 1)).shiftedPlan (m + 3) (fun _ => 0) (-1)
          (pPlan (m + 3 + 1))) := by
    have hL : ∑ i : Fin (m + 3 + 1), seq (m + 1) i ^ 2 = ∑ i : Fin (m + 3), seq m i ^ 2 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, seq_succ_zero, seq_succ]
      ring
    have hR : ∑ i : Fin (m + 3 + 1), seq m i ^ 2 = ∑ i : Fin (m + 3), seq m i ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, seq_end]
      ring
    rw [shiftedPlan_pPlan]
    simp only [pPlan_eq, cost_eq_sum]
    rw [hL, hR]
  refine ⟨fun k => ⟨?_, fun _ => ⟨?_, hcost.le⟩⟩, fun k => ⟨hcost, ?_⟩⟩
  · show (-1 : ℝ) = -((-1) ^ 2 - pPlan (m + 3 + 1) 0) ^ 2
    rw [hp0]
    norm_num
  · show (problem.withTerminal (Icc 0 1)).Adm (m + 3 + 1) (-1) (pPlan (m + 3 + 1))
    rw [pPlan_eq]
    exact adm_seq (m + 1) 0
  · show pPlan (m + 3 + 1) 0 ^ 2 = 0
    rw [hp0]
    norm_num

end Example1

end MPC
