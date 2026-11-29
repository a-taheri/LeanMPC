import LeanMPC.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Closed-loop guarantees for every admissible solver

`TerminalLaw` states the terminal conditions for a terminal control law `κ`. `shift` is the plan
that drops the applied input and appends the terminal input. A `Run` is a closed-loop sequence in
which the solver is only required to return an admissible plan whose cost exceeds the cost of the
shifted plan by at most a tolerance, whenever the shifted plan is admissible. An exact solver, a
solver with a suboptimality tolerance and a solver that returns its warm start all meet this
requirement.

Main results, for every run that starts with an admissible plan:
* `Run.admissible`, `Run.constraint`, `Run.mem_feasible`: recursive feasibility and constraint
  satisfaction at all times,
* `Run.cost_step`: decrease of the plan cost by the stage cost, up to the tolerance,
* `Run.sum_stage_le`: bound on the accumulated closed-loop stage cost,
* `Run.summable_stage`, `Run.tendsto_stage`, `Run.tendsto_of_le_stage`: convergence of the
  closed-loop stage cost to zero for summable tolerances and nonnegative costs,
* `value_next_le`, `value_decrease`, `value_succ_le`: the statements for the optimal value,
* `exists_run`, `exists_run_admissible`: closed-loop sequences exist, also with an admissible
  start, hence the hypotheses of the guarantees can be met together.
-/

namespace LeanMPC

namespace Problem

variable {X U : Type*} (P : Problem X U)

/-- Terminal conditions for a terminal control law `κ`: on the terminal set, `κ` is admissible,
keeps the state in the terminal set, and decreases the terminal cost by the stage cost. -/
structure TerminalLaw (κ : X → U) : Prop where
  admissible : ∀ x ∈ P.Xf, (x, κ x) ∈ P.Z
  invariant : ∀ x ∈ P.Xf, P.f x (κ x) ∈ P.Xf
  decrease : ∀ x ∈ P.Xf, P.ℓ x (κ x) + P.Vf (P.f x (κ x)) ≤ P.Vf x

/-- The plan `us` with the terminal input appended. -/
def extend (κ : X → U) (x : X) (us : List U) : List U := us ++ [κ (P.final x us)]

/-- The plan `a :: r` at `x`, shifted: the input `a` is dropped and the terminal input is
appended. It is a plan for the successor state `f x a`. -/
def shift (κ : X → U) (x : X) (a : U) (r : List U) : List U := P.extend κ (P.f x a) r

variable {P} {κ : X → U}

@[simp] theorem extend_length (x : X) (us : List U) :
    (P.extend κ x us).length = us.length + 1 := by
  simp [extend]

@[simp] theorem shift_length (x : X) (a : U) (r : List U) :
    (P.shift κ x a r).length = (a :: r).length := by
  simp [shift]

theorem extend_admissible (hκ : P.TerminalLaw κ) {x : X} {us : List U}
    (h : P.Admissible x us) : P.Admissible x (P.extend κ x us) :=
  P.admissible_snoc h (hκ.admissible _ (P.final_mem_Xf h)) (hκ.invariant _ (P.final_mem_Xf h))

theorem extend_cost_le (hκ : P.TerminalLaw κ) {x : X} {us : List U}
    (h : P.Admissible x us) : P.cost x (P.extend κ x us) ≤ P.cost x us := by
  have hd := hκ.decrease _ (P.final_mem_Xf h)
  unfold extend
  rw [cost_snoc]
  linarith

/-- The shifted plan is admissible at the successor state. -/
theorem shift_admissible (hκ : P.TerminalLaw κ) {x : X} {a : U} {r : List U}
    (h : P.Admissible x (a :: r)) : P.Admissible (P.f x a) (P.shift κ x a r) := by
  obtain ⟨-, h2⟩ := h
  exact extend_admissible hκ h2

/-- The shifted plan costs at most the cost of the plan minus the first stage cost. -/
theorem shift_cost_le (hκ : P.TerminalLaw κ) {x : X} {a : U} {r : List U}
    (h : P.Admissible x (a :: r)) :
    P.cost (P.f x a) (P.shift κ x a r) ≤ P.cost x (a :: r) - P.ℓ x a := by
  obtain ⟨-, h2⟩ := h
  have he := extend_cost_le hκ h2
  rw [cost_cons]
  unfold shift
  linarith

/-- The feasible sets are nested in the horizon. -/
theorem feasible_subset_succ (hκ : P.TerminalLaw κ) (N : ℕ) :
    P.Feasible N ⊆ P.Feasible (N + 1) := by
  rintro x ⟨us, hlen, h⟩
  exact ⟨P.extend κ x us, by rw [extend_length, hlen], extend_admissible hκ h⟩

/-- The successor of a state under the first input of an admissible plan of length `N` is
feasible at horizon `N`. -/
theorem succ_mem_feasible (hκ : P.TerminalLaw κ) {N : ℕ} {x : X} {a : U} {r : List U}
    (hlen : (a :: r).length = N) (h : P.Admissible x (a :: r)) : P.f x a ∈ P.Feasible N :=
  ⟨P.shift κ x a r, by rw [shift_length, hlen], shift_admissible hκ h⟩

/-! ### Optimal value -/

/-- The optimal value at the successor state is at most the cost of the plan minus the first
stage cost, for every admissible plan. -/
theorem value_next_le (hκ : P.TerminalLaw κ) {N : ℕ} {x : X} {a : U} {r : List U}
    (hlen : (a :: r).length = N) (h : P.Admissible x (a :: r))
    (hb : BddBelow (P.costSet N (P.f x a))) :
    P.value N (P.f x a) ≤ P.cost x (a :: r) - P.ℓ x a :=
  (P.value_le_cost hb (by rw [shift_length, hlen]) (shift_admissible hκ h)).trans
    (shift_cost_le hκ h)

/-- Decrease of the optimal value along a plan that is optimal up to `ε`. -/
theorem value_decrease (hκ : P.TerminalLaw κ) {N : ℕ} {x : X} {a : U} {r : List U} {ε : ℝ}
    (hlen : (a :: r).length = N) (h : P.Admissible x (a :: r))
    (hb : BddBelow (P.costSet N (P.f x a))) (hopt : P.cost x (a :: r) ≤ P.value N x + ε) :
    P.value N (P.f x a) ≤ P.value N x - P.ℓ x a + ε := by
  have := value_next_le hκ hlen h hb
  linarith

/-- The optimal value does not increase with the horizon. -/
theorem value_succ_le (hκ : P.TerminalLaw κ) {N : ℕ} {x : X} (hx : x ∈ P.Feasible N)
    (hb : BddBelow (P.costSet (N + 1) x)) : P.value (N + 1) x ≤ P.value N x := by
  obtain ⟨us0, hlen0, h0⟩ := hx
  refine le_csInf ⟨P.cost x us0, us0, hlen0, h0, rfl⟩ ?_
  rintro c ⟨us, hlen, h, rfl⟩
  exact (P.value_le_cost hb (by rw [extend_length, hlen]) (extend_admissible hκ h)).trans
    (extend_cost_le hκ h)

/-! ### Closed-loop runs -/

/-- A closed-loop run with tolerances `ε`. At time `k` the state is `x k`, the plan is
`a k :: r k` and the input `a k` is applied. The solver is required to return, whenever the
shifted plan is admissible, an admissible plan that costs at most `ε k` more than the shifted
plan. Nothing else is assumed on the solver. -/
structure Run (P : Problem X U) (κ : X → U) (ε : ℕ → ℝ) (x : ℕ → X) (a : ℕ → U)
    (r : ℕ → List U) : Prop where
  step : ∀ k, x (k + 1) = P.f (x k) (a k)
  solver : ∀ k, P.Admissible (x (k + 1)) (P.shift κ (x k) (a k) (r k)) →
    P.Admissible (x (k + 1)) (a (k + 1) :: r (k + 1)) ∧
      P.cost (x (k + 1)) (a (k + 1) :: r (k + 1)) ≤
        P.cost (x (k + 1)) (P.shift κ (x k) (a k) (r k)) + ε k

namespace Run

variable {ε : ℕ → ℝ} {x : ℕ → X} {a : ℕ → U} {r : ℕ → List U}

/-- Recursive feasibility: the plan is admissible at every time. -/
theorem admissible (hκ : P.TerminalLaw κ) (hrun : Run P κ ε x a r)
    (h0 : P.Admissible (x 0) (a 0 :: r 0)) : ∀ k, P.Admissible (x k) (a k :: r k) := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hs : P.Admissible (x (k + 1)) (P.shift κ (x k) (a k) (r k)) := by
      rw [hrun.step k]
      exact shift_admissible hκ ih
    exact (hrun.solver k hs).1

/-- Constraint satisfaction at every time. -/
theorem constraint (hκ : P.TerminalLaw κ) (hrun : Run P κ ε x a r)
    (h0 : P.Admissible (x 0) (a 0 :: r 0)) (k : ℕ) : (x k, a k) ∈ P.Z := by
  obtain ⟨h1, -⟩ := hrun.admissible hκ h0 k
  exact h1

/-- If the plans have length `N`, the state is feasible at horizon `N` at every time. -/
theorem mem_feasible (hκ : P.TerminalLaw κ) (hrun : Run P κ ε x a r)
    (h0 : P.Admissible (x 0) (a 0 :: r 0)) {N : ℕ} (hN : ∀ k, (a k :: r k).length = N)
    (k : ℕ) : x k ∈ P.Feasible N :=
  ⟨a k :: r k, hN k, hrun.admissible hκ h0 k⟩

/-- The plan cost decreases by the stage cost, up to the tolerance. -/
theorem cost_step (hκ : P.TerminalLaw κ) (hrun : Run P κ ε x a r)
    (h0 : P.Admissible (x 0) (a 0 :: r 0)) (k : ℕ) :
    P.cost (x (k + 1)) (a (k + 1) :: r (k + 1)) ≤
      P.cost (x k) (a k :: r k) - P.ℓ (x k) (a k) + ε k := by
  have hk := hrun.admissible hκ h0 k
  have hx := hrun.step k
  have hs : P.Admissible (x (k + 1)) (P.shift κ (x k) (a k) (r k)) := by
    rw [hx]
    exact shift_admissible hκ hk
  have h1 := (hrun.solver k hs).2
  have h2 := shift_cost_le hκ hk
  rw [← hx] at h2
  linarith

/-- Bound on the accumulated closed-loop stage cost. -/
theorem sum_stage_le (hκ : P.TerminalLaw κ) (hrun : Run P κ ε x a r)
    (h0 : P.Admissible (x 0) (a 0 :: r 0)) (T : ℕ) :
    ∑ k ∈ Finset.range T, P.ℓ (x k) (a k) ≤
      P.cost (x 0) (a 0 :: r 0) - P.cost (x T) (a T :: r T) + ∑ k ∈ Finset.range T, ε k := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := hrun.cost_step hκ h0 T
    linarith

/-- With nonnegative costs and a constant tolerance `ε₀`, the stage cost accumulated over `T`
steps is at most the initial cost plus `T * ε₀`. Hence its average over `T` steps is at most
the initial cost divided by `T`, plus `ε₀`. -/
theorem sum_stage_le_of_const {ε₀ : ℝ} (hκ : P.TerminalLaw κ)
    (hrun : Run P κ (fun _ => ε₀) x a r) (h0 : P.Admissible (x 0) (a 0 :: r 0))
    (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x) (T : ℕ) :
    ∑ k ∈ Finset.range T, P.ℓ (x k) (a k) ≤ P.cost (x 0) (a 0 :: r 0) + T * ε₀ := by
  have h1 := hrun.sum_stage_le hκ h0 T
  have h2 := P.cost_nonneg hℓ hV (x T) (a T :: r T)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  linarith

/-- With nonnegative costs and summable tolerances, the closed-loop stage cost is summable. -/
theorem summable_stage (hκ : P.TerminalLaw κ) (hrun : Run P κ ε x a r)
    (h0 : P.Admissible (x 0) (a 0 :: r 0)) (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x)
    (hε0 : ∀ k, 0 ≤ ε k) (hε : Summable ε) : Summable fun k => P.ℓ (x k) (a k) := by
  refine summable_of_sum_range_le (c := P.cost (x 0) (a 0 :: r 0) + ∑' k, ε k)
    (fun k => hℓ _ _) (fun T => ?_)
  have h1 := hrun.sum_stage_le hκ h0 T
  have h2 := P.cost_nonneg hℓ hV (x T) (a T :: r T)
  have h3 : ∑ k ∈ Finset.range T, ε k ≤ ∑' k, ε k :=
    hε.sum_le_tsum _ (fun k _ => hε0 k)
  linarith

/-- The total closed-loop stage cost is at most the initial plan cost plus the total
tolerance. -/
theorem tsum_stage_le (hκ : P.TerminalLaw κ) (hrun : Run P κ ε x a r)
    (h0 : P.Admissible (x 0) (a 0 :: r 0)) (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x)
    (hε0 : ∀ k, 0 ≤ ε k) (hε : Summable ε) :
    ∑' k, P.ℓ (x k) (a k) ≤ P.cost (x 0) (a 0 :: r 0) + ∑' k, ε k := by
  refine (hrun.summable_stage hκ h0 hℓ hV hε0 hε).tsum_le_of_sum_range_le (fun T => ?_)
  have h1 := hrun.sum_stage_le hκ h0 T
  have h2 := P.cost_nonneg hℓ hV (x T) (a T :: r T)
  have h3 : ∑ k ∈ Finset.range T, ε k ≤ ∑' k, ε k :=
    hε.sum_le_tsum _ (fun k _ => hε0 k)
  linarith

/-- The closed-loop stage cost converges to zero. -/
theorem tendsto_stage (hκ : P.TerminalLaw κ) (hrun : Run P κ ε x a r)
    (h0 : P.Admissible (x 0) (a 0 :: r 0)) (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x)
    (hε0 : ∀ k, 0 ≤ ε k) (hε : Summable ε) :
    Filter.Tendsto (fun k => P.ℓ (x k) (a k)) Filter.atTop (nhds 0) :=
  (hrun.summable_stage hκ h0 hℓ hV hε0 hε).tendsto_atTop_zero

/-- Every nonnegative function of the state that the stage cost dominates converges to zero
along the run. -/
theorem tendsto_of_le_stage (hκ : P.TerminalLaw κ) (hrun : Run P κ ε x a r)
    (h0 : P.Admissible (x 0) (a 0 :: r 0)) (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x)
    (hε0 : ∀ k, 0 ≤ ε k) (hε : Summable ε) (σ : X → ℝ) (hσ0 : ∀ x, 0 ≤ σ x)
    (hσ : ∀ x u, σ x ≤ P.ℓ x u) :
    Filter.Tendsto (fun k => σ (x k)) Filter.atTop (nhds 0) :=
  squeeze_zero (fun k => hσ0 (x k)) (fun k => hσ (x k) (a k))
    (hrun.tendsto_stage hκ h0 hℓ hV hε0 hε)

end Run

/-! ### Closed-loop sequences exist -/

/-- One step of the controller that applies the first input and keeps the shifted sequence. -/
def shiftStep (P : Problem X U) (κ : X → U) (s : X × U × List U) : X × U × List U :=
  match P.shift κ s.1 s.2.1 s.2.2 with
  | [] => (P.f s.1 s.2.1, s.2.1, [])
  | b :: t => (P.f s.1 s.2.1, b, t)

theorem shiftStep_fst (s : X × U × List U) : (shiftStep P κ s).1 = P.f s.1 s.2.1 := by
  unfold shiftStep
  split <;> rfl

theorem shiftStep_snd (s : X × U × List U) :
    (shiftStep P κ s).2.1 :: (shiftStep P κ s).2.2 = P.shift κ s.1 s.2.1 s.2.2 := by
  unfold shiftStep
  split
  · next h =>
    have hlen := shift_length (P := P) (κ := κ) s.1 s.2.1 s.2.2
    rw [h] at hlen
    simp at hlen
  · next b t h => exact h.symm

/-- The requirement on the solver can be met: from every state and every input sequence, the
controller that returns the shifted sequence generates a closed-loop sequence with zero
tolerances, and its input sequences keep their length. -/
theorem exists_run (P : Problem X U) (κ : X → U) (x₀ : X) (a₀ : U) (r₀ : List U) :
    ∃ (x : ℕ → X) (a : ℕ → U) (r : ℕ → List U),
      x 0 = x₀ ∧ a 0 = a₀ ∧ r 0 = r₀ ∧ Run P κ (fun _ => 0) x a r ∧
        ∀ k, (a k :: r k).length = (a₀ :: r₀).length := by
  let s : ℕ → X × U × List U := fun k => (shiftStep P κ)^[k] (x₀, a₀, r₀)
  have hs : ∀ k, s (k + 1) = shiftStep P κ (s k) := fun k =>
    Function.iterate_succ_apply' _ _ _
  have h2 : ∀ k, (s (k + 1)).2.1 :: (s (k + 1)).2.2 = P.shift κ (s k).1 (s k).2.1 (s k).2.2 := by
    intro k
    rw [hs k, shiftStep_snd]
  refine ⟨fun k => (s k).1, fun k => (s k).2.1, fun k => (s k).2.2, rfl, rfl, rfl, ⟨?_, ?_⟩, ?_⟩
  · intro k
    show (s (k + 1)).1 = P.f (s k).1 (s k).2.1
    rw [hs k, shiftStep_fst]
  · intro k hadm
    show P.Admissible (s (k + 1)).1 ((s (k + 1)).2.1 :: (s (k + 1)).2.2) ∧
      P.cost (s (k + 1)).1 ((s (k + 1)).2.1 :: (s (k + 1)).2.2) ≤
        P.cost (s (k + 1)).1 (P.shift κ (s k).1 (s k).2.1 (s k).2.2) + 0
    rw [h2 k, add_zero]
    exact ⟨hadm, le_refl _⟩
  · intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show ((s (k + 1)).2.1 :: (s (k + 1)).2.2).length = _
      rw [h2 k, shift_length]
      exact ih

/-- Under the terminal conditions, every terminal state is feasible at every horizon. -/
theorem Xf_subset_feasible (hκ : P.TerminalLaw κ) (N : ℕ) : P.Xf ⊆ P.Feasible N := by
  intro x hx
  induction N with
  | zero => exact ⟨[], rfl, hx⟩
  | succ N ih => exact feasible_subset_succ hκ N ih

/-- The hypotheses of the closed-loop guarantees can be met together: from every state that is
feasible at horizon `N + 1`, a closed-loop sequence with zero tolerances exists that starts with
an admissible input sequence and whose input sequences have length `N + 1`. By
`Xf_subset_feasible`, such states exist as soon as the terminal set is nonempty. -/
theorem exists_run_admissible (P : Problem X U) (κ : X → U) {N : ℕ} {x₀ : X}
    (hx : x₀ ∈ P.Feasible (N + 1)) :
    ∃ (x : ℕ → X) (a : ℕ → U) (r : ℕ → List U),
      x 0 = x₀ ∧ Run P κ (fun _ => 0) x a r ∧ P.Admissible (x 0) (a 0 :: r 0) ∧
        ∀ k, (a k :: r k).length = N + 1 := by
  obtain ⟨us, hlen, hadm⟩ := hx
  cases us with
  | nil => simp at hlen
  | cons a₀ r₀ =>
    obtain ⟨x, a, r, hx0, ha0, hr0, hrun, hlenk⟩ := exists_run P κ x₀ a₀ r₀
    refine ⟨x, a, r, hx0, hrun, ?_, ?_⟩
    · rw [hx0, ha0, hr0]
      exact hadm
    · intro k
      rw [hlenk k]
      exact hlen

end Problem

end LeanMPC
