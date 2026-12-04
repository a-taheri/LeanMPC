import LeanMPC.ClosedLoop

/-!
# Non-deterministic systems: model predictive control with feedback laws

In a non-deterministic system the successor of the state `x` under the input `u` is any element
of a set `F x u`. A plan is a list of feedback laws `X → U`: the first law is applied to the
current state, and the remaining laws are applied along every trajectory of the prediction.
A plan is admissible at `x` if the constraints hold at every successor along the plan and the
final states are terminal. `CostLe x πs c` states that `c` bounds the cost of the plan, the stage
costs plus the terminal cost, whichever successor is taken at each step. Both are defined by
recursion on the plan.

A deterministic `Problem` is the special case with singleton successor sets
(`admissible_ofProblem`, `costLe_ofProblem`, `terminalLaw_ofProblem`).

The terminal conditions are the robust ones: for every possible successor, the terminal set is
invariant (`TerminalSet`) and the terminal cost decreases by the stage cost (`TerminalLaw`). The
shifted plan consists of the remaining laws followed by the terminal law, and it is a plan at
every possible successor.

Main results, for every closed-loop sequence that starts with an admissible plan:
* `Run.admissible`, `Run.constraint`: recursive feasibility and constraint satisfaction for every
  realization of the non-determinism; they need only `TerminalSet`, hence they hold for
  disturbances that do not vanish at the origin,
* `Run.costLe`: the upper bound of the cost of the plan decreases by the stage cost,
* `Run.sum_stage_le`, `Run.summable_stage`, `Run.tendsto_stage`, `Run.tendsto_of_le_stage`:
  convergence of the stage cost along every realization, for nonnegative costs and nonempty
  successor sets; they need `TerminalLaw`.
-/

namespace LeanMPC

/-- Data of a model predictive controller for a non-deterministic system. -/
structure NDProblem (X U : Type*) where
  /-- set of possible successors, `x⁺ ∈ F x u` -/
  F : X → U → Set X
  /-- mixed constraints on state and input -/
  Z : Set (X × U)
  /-- terminal set -/
  Xf : Set X
  /-- stage cost -/
  ℓ : X → U → ℝ
  /-- terminal cost -/
  Vf : X → ℝ

namespace NDProblem

variable {X U : Type*} (P : NDProblem X U)

/-- A plan of feedback laws is admissible at `x` if the first law satisfies the constraints at `x`
and the rest of the plan is admissible at every possible successor; the empty plan is admissible
at the terminal states. -/
def Admissible : X → List (X → U) → Prop
  | x, [] => x ∈ P.Xf
  | x, π :: πs => (x, π x) ∈ P.Z ∧ ∀ y ∈ P.F x (π x), Admissible y πs

@[simp] theorem admissible_nil (x : X) : P.Admissible x [] ↔ x ∈ P.Xf := Iff.rfl

@[simp] theorem admissible_cons (x : X) (π : X → U) (πs : List (X → U)) :
    P.Admissible x (π :: πs) ↔ (x, π x) ∈ P.Z ∧ ∀ y ∈ P.F x (π x), P.Admissible y πs :=
  Iff.rfl

/-- `CostLe x πs c`: `c` bounds the cost of the plan `πs` from `x`, the cost being the stage costs
plus the terminal cost, whichever possible successor is taken at each step. For the empty plan it
is `Vf x ≤ c`; for `π :: πs` there is a bound `c'` for the rest of the plan at every possible
successor with `ℓ x (π x) + c' ≤ c`. -/
def CostLe : X → List (X → U) → ℝ → Prop
  | x, [], c => P.Vf x ≤ c
  | x, π :: πs, c => ∃ c' : ℝ, P.ℓ x (π x) + c' ≤ c ∧ ∀ y ∈ P.F x (π x), CostLe y πs c'

@[simp] theorem costLe_nil (x : X) (c : ℝ) : P.CostLe x [] c ↔ P.Vf x ≤ c := Iff.rfl

theorem costLe_cons (x : X) (π : X → U) (πs : List (X → U)) (c : ℝ) :
    P.CostLe x (π :: πs) c ↔
      ∃ c' : ℝ, P.ℓ x (π x) + c' ≤ c ∧ ∀ y ∈ P.F x (π x), P.CostLe y πs c' :=
  Iff.rfl

/-- Terminal conditions for a terminal control law `κ` that suffice for recursive feasibility: on
the terminal set, `κ` is admissible, and the terminal set is invariant for every possible
successor. -/
structure TerminalSet (κ : X → U) : Prop where
  admissible : ∀ x ∈ P.Xf, (x, κ x) ∈ P.Z
  invariant : ∀ x ∈ P.Xf, ∀ y ∈ P.F x (κ x), y ∈ P.Xf

/-- Terminal conditions for a terminal control law `κ`: the conditions of `TerminalSet`, and for
every possible successor the terminal cost decreases by the stage cost. -/
structure TerminalLaw (κ : X → U) : Prop extends TerminalSet P κ where
  decrease : ∀ x ∈ P.Xf, ∀ y ∈ P.F x (κ x), P.ℓ x (κ x) + P.Vf y ≤ P.Vf x

/-- Terminal conditions with a slack `δ`: the conditions of `TerminalSet`, and for every possible
successor the terminal cost decreases by the stage cost up to `δ`. This is the condition for
disturbances that do not vanish at the origin; `δ = 0` gives `TerminalLaw`. -/
structure PracticalTerminalLaw (κ : X → U) (δ : ℝ) : Prop extends TerminalSet P κ where
  decrease : ∀ x ∈ P.Xf, ∀ y ∈ P.F x (κ x), P.ℓ x (κ x) + P.Vf y ≤ P.Vf x + δ

theorem TerminalLaw.practical {P : NDProblem X U} {κ : X → U} (h : P.TerminalLaw κ) :
    P.PracticalTerminalLaw κ 0 :=
  ⟨h.toTerminalSet, fun x hx y hy => by
    have h1 := h.decrease x hx y hy
    linarith⟩

variable {P} {κ : X → U}

theorem CostLe.mono {x : X} {πs : List (X → U)} {c d : ℝ} (h : P.CostLe x πs c) (hcd : c ≤ d) :
    P.CostLe x πs d := by
  induction πs generalizing x c d with
  | nil => exact le_trans (show P.Vf x ≤ c from h) hcd
  | cons π πs ih =>
    obtain ⟨c', h1, h2⟩ := h
    exact Exists.intro c' (And.intro (le_trans h1 hcd) h2)

/-- With nonnegative costs and nonempty successor sets, every upper bound of the cost is
nonnegative. -/
theorem CostLe.nonneg {x : X} {πs : List (X → U)} {c : ℝ} (h : P.CostLe x πs c)
    (hF : ∀ x u, (P.F x u).Nonempty) (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x) :
    0 ≤ c := by
  induction πs generalizing x c with
  | nil => exact le_trans (hV x) (show P.Vf x ≤ c from h)
  | cons π πs ih =>
    obtain ⟨c', h1, h2⟩ := h
    obtain ⟨y, hy⟩ := hF x (π x)
    have h3 := ih (h2 y hy)
    have h4 := hℓ x (π x)
    linarith

/-- Appending the terminal law keeps an admissible plan admissible. -/
theorem admissible_append (hκ : P.TerminalSet κ) {πs : List (X → U)} {x : X}
    (h : P.Admissible x πs) : P.Admissible x (πs ++ [κ]) := by
  induction πs generalizing x with
  | nil => exact And.intro (hκ.admissible x h) (fun y hy => hκ.invariant x h y hy)
  | cons π πs ih =>
    obtain ⟨h1, h2⟩ := h
    exact And.intro h1 (fun y hy => ih (h2 y hy))

/-- Appending the terminal law does not increase an upper bound of the cost. -/
theorem costLe_append (hκ : P.TerminalLaw κ) {πs : List (X → U)} {x : X} {c : ℝ}
    (h : P.Admissible x πs) (hc : P.CostLe x πs c) : P.CostLe x (πs ++ [κ]) c := by
  induction πs generalizing x c with
  | nil =>
    have hc' : P.Vf x ≤ c := hc
    refine Exists.intro (c - P.ℓ x (κ x)) (And.intro (by linarith) (fun y hy => ?_))
    have hd := hκ.decrease x h y hy
    show P.Vf y ≤ c - P.ℓ x (κ x)
    linarith
  | cons π πs ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨c', hc1, hc2⟩ := hc
    exact Exists.intro c' (And.intro hc1 (fun y hy => ih (h2 y hy) (hc2 y hy)))

/-- The shifted plan, the remaining laws followed by the terminal law, is admissible at every
possible successor. -/
theorem shift_admissible (hκ : P.TerminalSet κ) {x : X} {π : X → U} {r : List (X → U)}
    (h : P.Admissible x (π :: r)) {y : X} (hy : y ∈ P.F x (π x)) :
    P.Admissible y (r ++ [κ]) :=
  admissible_append hκ (((P.admissible_cons x π r).1 h).2 y hy)

/-- At every possible successor, the shifted plan has the upper bound `c - ℓ x (π x)`. -/
theorem shift_costLe (hκ : P.TerminalLaw κ) {x : X} {π : X → U} {r : List (X → U)} {c : ℝ}
    (h : P.Admissible x (π :: r)) (hc : P.CostLe x (π :: r) c) {y : X}
    (hy : y ∈ P.F x (π x)) : P.CostLe y (r ++ [κ]) (c - P.ℓ x (π x)) := by
  obtain ⟨c', h1, h2⟩ := hc
  have h3 : P.CostLe y r (c - P.ℓ x (π x)) := (h2 y hy).mono (by linarith)
  exact costLe_append hκ (((P.admissible_cons x π r).1 h).2 y hy) h3

/-- Appending the terminal law increases an upper bound of the cost by at most the slack. -/
theorem costLe_append_slack {δ : ℝ} (hκ : P.PracticalTerminalLaw κ δ) {πs : List (X → U)}
    {x : X} {c : ℝ} (h : P.Admissible x πs) (hc : P.CostLe x πs c) :
    P.CostLe x (πs ++ [κ]) (c + δ) := by
  induction πs generalizing x c with
  | nil =>
    have hc' : P.Vf x ≤ c := hc
    refine Exists.intro (c + δ - P.ℓ x (κ x)) (And.intro (by linarith) (fun y hy => ?_))
    have hd := hκ.decrease x h y hy
    show P.Vf y ≤ c + δ - P.ℓ x (κ x)
    linarith
  | cons π πs ih =>
    obtain ⟨h1, h2⟩ := h
    obtain ⟨c', hc1, hc2⟩ := hc
    refine Exists.intro (c' + δ) (And.intro (by linarith) (fun y hy => ?_))
    exact ih (h2 y hy) (hc2 y hy)

/-- At every possible successor, the shifted plan has the upper bound `c - ℓ x (π x) + δ`. -/
theorem shift_costLe_slack {δ : ℝ} (hκ : P.PracticalTerminalLaw κ δ) {x : X} {π : X → U}
    {r : List (X → U)} {c : ℝ} (h : P.Admissible x (π :: r)) (hc : P.CostLe x (π :: r) c)
    {y : X} (hy : y ∈ P.F x (π x)) : P.CostLe y (r ++ [κ]) (c - P.ℓ x (π x) + δ) := by
  obtain ⟨c', h1, h2⟩ := hc
  have h3 : P.CostLe y r (c - P.ℓ x (π x)) := (h2 y hy).mono (by linarith)
  exact costLe_append_slack hκ (((P.admissible_cons x π r).1 h).2 y hy) h3

/-! ### Closed-loop sequences -/

/-- The requirement on the solver. At time `k + 1` the state is `x (k + 1)` and the plan is
`π (k + 1) :: r (k + 1)`. Whenever the shifted plan is admissible, the solver returns an
admissible plan whose cost bounds include those of the shifted plan. Nothing else is assumed. -/
def SolverOK (P : NDProblem X U) (κ : X → U) (x : ℕ → X) (π : ℕ → X → U)
    (r : ℕ → List (X → U)) : Prop :=
  ∀ k, P.Admissible (x (k + 1)) (r k ++ [κ]) →
    P.Admissible (x (k + 1)) (π (k + 1) :: r (k + 1)) ∧
      ∀ c : ℝ, P.CostLe (x (k + 1)) (r k ++ [κ]) c →
        P.CostLe (x (k + 1)) (π (k + 1) :: r (k + 1)) c

/-- A closed-loop sequence. At time `k` the state is `x k`, the plan is `π k :: r k` and the
input `π k (x k)` is applied. The next state is any possible successor, and the solver meets
`SolverOK`. -/
structure Run (P : NDProblem X U) (κ : X → U) (x : ℕ → X) (π : ℕ → X → U)
    (r : ℕ → List (X → U)) : Prop where
  step : ∀ k, x (k + 1) ∈ P.F (x k) (π k (x k))
  solver : SolverOK P κ x π r

namespace Run

variable {x : ℕ → X} {π : ℕ → X → U} {r : ℕ → List (X → U)}

/-- Recursive feasibility: the plan is admissible at every time. -/
theorem admissible (hκ : P.TerminalSet κ) (hrun : Run P κ x π r)
    (h0 : P.Admissible (x 0) (π 0 :: r 0)) : ∀ k, P.Admissible (x k) (π k :: r k) := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hs : P.Admissible (x (k + 1)) (r k ++ [κ]) := shift_admissible hκ ih (hrun.step k)
    exact (hrun.solver k hs).1

/-- Constraint satisfaction at every time. -/
theorem constraint (hκ : P.TerminalSet κ) (hrun : Run P κ x π r)
    (h0 : P.Admissible (x 0) (π 0 :: r 0)) (k : ℕ) : (x k, π k (x k)) ∈ P.Z := by
  obtain ⟨h1, -⟩ := hrun.admissible hκ h0 k
  exact h1

/-- The upper bound of the cost of the plan decreases by the stage cost. -/
theorem costLe (hκ : P.TerminalLaw κ) (hrun : Run P κ x π r)
    (h0 : P.Admissible (x 0) (π 0 :: r 0)) {c₀ : ℝ} (hc₀ : P.CostLe (x 0) (π 0 :: r 0) c₀)
    (k : ℕ) :
    P.CostLe (x k) (π k :: r k) (c₀ - ∑ i ∈ Finset.range k, P.ℓ (x i) (π i (x i))) := by
  induction k with
  | zero => simpa using hc₀
  | succ k ih =>
    have hk := hrun.admissible hκ.toTerminalSet h0 k
    have hy := hrun.step k
    have hs := shift_admissible hκ.toTerminalSet hk hy
    have hcs := shift_costLe hκ hk ih hy
    have h := (hrun.solver k hs).2 _ hcs
    rw [Finset.sum_range_succ]
    refine h.mono (le_of_eq ?_)
    ring

/-- Bound on the accumulated stage cost along every realization. -/
theorem sum_stage_le (hκ : P.TerminalLaw κ) (hrun : Run P κ x π r)
    (h0 : P.Admissible (x 0) (π 0 :: r 0)) {c₀ : ℝ} (hc₀ : P.CostLe (x 0) (π 0 :: r 0) c₀)
    (hF : ∀ x u, (P.F x u).Nonempty) (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x)
    (T : ℕ) : ∑ k ∈ Finset.range T, P.ℓ (x k) (π k (x k)) ≤ c₀ := by
  have h1 := (hrun.costLe hκ h0 hc₀ T).nonneg hF hℓ hV
  linarith

/-- With nonnegative costs, the stage cost along every realization is summable. -/
theorem summable_stage (hκ : P.TerminalLaw κ) (hrun : Run P κ x π r)
    (h0 : P.Admissible (x 0) (π 0 :: r 0)) {c₀ : ℝ} (hc₀ : P.CostLe (x 0) (π 0 :: r 0) c₀)
    (hF : ∀ x u, (P.F x u).Nonempty) (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x) :
    Summable fun k => P.ℓ (x k) (π k (x k)) :=
  summable_of_sum_range_le (c := c₀) (fun _ => hℓ _ _)
    (fun T => hrun.sum_stage_le hκ h0 hc₀ hF hℓ hV T)

/-- The stage cost along every realization converges to zero. -/
theorem tendsto_stage (hκ : P.TerminalLaw κ) (hrun : Run P κ x π r)
    (h0 : P.Admissible (x 0) (π 0 :: r 0)) {c₀ : ℝ} (hc₀ : P.CostLe (x 0) (π 0 :: r 0) c₀)
    (hF : ∀ x u, (P.F x u).Nonempty) (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x) :
    Filter.Tendsto (fun k => P.ℓ (x k) (π k (x k))) Filter.atTop (nhds 0) :=
  (hrun.summable_stage hκ h0 hc₀ hF hℓ hV).tendsto_atTop_zero

/-- Every nonnegative function of the state that the stage cost dominates converges to zero
along every realization. -/
theorem tendsto_of_le_stage (hκ : P.TerminalLaw κ) (hrun : Run P κ x π r)
    (h0 : P.Admissible (x 0) (π 0 :: r 0)) {c₀ : ℝ} (hc₀ : P.CostLe (x 0) (π 0 :: r 0) c₀)
    (hF : ∀ x u, (P.F x u).Nonempty) (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x)
    (σ : X → ℝ) (hσ0 : ∀ x, 0 ≤ σ x) (hσ : ∀ x u, σ x ≤ P.ℓ x u) :
    Filter.Tendsto (fun k => σ (x k)) Filter.atTop (nhds 0) :=
  squeeze_zero (fun k => hσ0 (x k)) (fun k => hσ (x k) (π k (x k)))
    (hrun.tendsto_stage hκ h0 hc₀ hF hℓ hV)

/-- With a slack `δ`, the upper bound of the cost of the plan decreases by the stage cost up to
`δ` at every step. -/
theorem costLe_slack {δ : ℝ} (hκ : P.PracticalTerminalLaw κ δ) (hrun : Run P κ x π r)
    (h0 : P.Admissible (x 0) (π 0 :: r 0)) {c₀ : ℝ} (hc₀ : P.CostLe (x 0) (π 0 :: r 0) c₀)
    (k : ℕ) :
    P.CostLe (x k) (π k :: r k)
      (c₀ - ∑ i ∈ Finset.range k, P.ℓ (x i) (π i (x i)) + k * δ) := by
  induction k with
  | zero => simpa using hc₀
  | succ k ih =>
    have hk := hrun.admissible hκ.toTerminalSet h0 k
    have hy := hrun.step k
    have hs := shift_admissible hκ.toTerminalSet hk hy
    have hcs := shift_costLe_slack hκ hk ih hy
    have h := (hrun.solver k hs).2 _ hcs
    rw [Finset.sum_range_succ]
    refine h.mono (le_of_eq ?_)
    push_cast
    ring

/-- With a slack `δ`, the stage cost accumulated over `T` steps along every realization is at
most `c₀ + T δ`. -/
theorem sum_stage_le_slack {δ : ℝ} (hκ : P.PracticalTerminalLaw κ δ) (hrun : Run P κ x π r)
    (h0 : P.Admissible (x 0) (π 0 :: r 0)) {c₀ : ℝ} (hc₀ : P.CostLe (x 0) (π 0 :: r 0) c₀)
    (hF : ∀ x u, (P.F x u).Nonempty) (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x)
    (T : ℕ) : ∑ k ∈ Finset.range T, P.ℓ (x k) (π k (x k)) ≤ c₀ + T * δ := by
  have h1 := (hrun.costLe_slack hκ h0 hc₀ T).nonneg hF hℓ hV
  linarith

/-- Practical convergence: for every `ε > 0`, the stage cost along every realization is at most
`δ + ε` at infinitely many times. -/
theorem frequently_stage_le_slack {δ : ℝ} (hκ : P.PracticalTerminalLaw κ δ)
    (hrun : Run P κ x π r) (h0 : P.Admissible (x 0) (π 0 :: r 0)) {c₀ : ℝ}
    (hc₀ : P.CostLe (x 0) (π 0 :: r 0) c₀) (hF : ∀ x u, (P.F x u).Nonempty)
    (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hV : ∀ x, 0 ≤ P.Vf x) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in Filter.atTop, P.ℓ (x k) (π k (x k)) ≤ δ + ε := by
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hcon
  have hlow : ∀ T : ℕ, N ≤ T →
      ((T : ℝ) - N) * (δ + ε) ≤ ∑ k ∈ Finset.range T, P.ℓ (x k) (π k (x k)) := by
    intro T hT
    induction T, hT using Nat.le_induction with
    | base =>
      rw [sub_self, zero_mul]
      exact Finset.sum_nonneg (fun k _ => hℓ _ _)
    | succ T hT ih =>
      rw [Finset.sum_range_succ]
      have h1 := not_le.1 (hN T hT)
      push_cast
      nlinarith
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt ((c₀ + N * (δ + ε)) / ε)
  have hNT : N ≤ max T₀ N := le_max_right _ _
  have hTT : (T₀ : ℝ) ≤ (max T₀ N : ℕ) := by exact_mod_cast le_max_left _ _
  have h2 := hlow (max T₀ N) hNT
  have h3 := hrun.sum_stage_le_slack hκ h0 hc₀ hF hℓ hV (max T₀ N)
  have h4 : (c₀ + N * (δ + ε)) / ε * ε = c₀ + N * (δ + ε) := div_mul_cancel₀ _ hε.ne'
  have h5 : (c₀ + N * (δ + ε)) / ε * ε < (max T₀ N : ℕ) * ε :=
    mul_lt_mul_of_pos_right (lt_of_lt_of_le hT₀ hTT) hε
  nlinarith

end Run

/-! ### Closed-loop sequences exist -/

/-- The first law and the remaining laws of the shifted plan `r ++ [κ]`. -/
def shiftHead (κ : X → U) : List (X → U) → (X → U) × List (X → U)
  | [] => (κ, [])
  | π :: πs => (π, πs ++ [κ])

theorem shiftHead_eq (κ : X → U) (r : List (X → U)) :
    (shiftHead κ r).1 :: (shiftHead κ r).2 = r ++ [κ] := by
  cases r with
  | nil => rfl
  | cons π πs => rfl

/-- One step of a controller that applies the first law, keeps the shifted plan and moves the
state to some possible successor. -/
noncomputable def nextState (hF : ∀ x u, (P.F x u).Nonempty) (κ : X → U)
    (s : X × (X → U) × List (X → U)) : X × (X → U) × List (X → U) :=
  ((hF s.1 (s.2.1 s.1)).some, (shiftHead κ s.2.2).1, (shiftHead κ s.2.2).2)

theorem nextState_mem (hF : ∀ x u, (P.F x u).Nonempty) (κ : X → U)
    (s : X × (X → U) × List (X → U)) :
    (nextState hF κ s).1 ∈ P.F s.1 (s.2.1 s.1) :=
  (hF s.1 (s.2.1 s.1)).some_mem

theorem nextState_plan (hF : ∀ x u, (P.F x u).Nonempty) (κ : X → U)
    (s : X × (X → U) × List (X → U)) :
    (nextState hF κ s).2.1 :: (nextState hF κ s).2.2 = s.2.2 ++ [κ] :=
  shiftHead_eq κ s.2.2

/-- The requirement on the solver can be met: with nonempty successor sets, from every state and
every plan, the controller that returns the shifted plan generates a closed-loop sequence, and
its plans keep their length. -/
theorem exists_run (hF : ∀ x u, (P.F x u).Nonempty) (κ : X → U) (x₀ : X) (π₀ : X → U)
    (r₀ : List (X → U)) :
    ∃ (x : ℕ → X) (π : ℕ → X → U) (r : ℕ → List (X → U)),
      x 0 = x₀ ∧ π 0 = π₀ ∧ r 0 = r₀ ∧ Run P κ x π r ∧
        ∀ k, (π k :: r k).length = (π₀ :: r₀).length := by
  let s : ℕ → X × (X → U) × List (X → U) := fun k => (nextState hF κ)^[k] (x₀, π₀, r₀)
  have hs : ∀ k, s (k + 1) = nextState hF κ (s k) := fun k =>
    Function.iterate_succ_apply' _ _ _
  have h2 : ∀ k, (s (k + 1)).2.1 :: (s (k + 1)).2.2 = (s k).2.2 ++ [κ] := by
    intro k
    rw [hs k]
    exact nextState_plan hF κ (s k)
  refine ⟨fun k => (s k).1, fun k => (s k).2.1, fun k => (s k).2.2, rfl, rfl, rfl, ⟨?_, ?_⟩, ?_⟩
  · intro k
    show (s (k + 1)).1 ∈ P.F (s k).1 ((s k).2.1 (s k).1)
    rw [hs k]
    exact nextState_mem hF κ (s k)
  · intro k hadm
    show P.Admissible (s (k + 1)).1 ((s (k + 1)).2.1 :: (s (k + 1)).2.2) ∧
      ∀ c : ℝ, P.CostLe (s (k + 1)).1 ((s k).2.2 ++ [κ]) c →
        P.CostLe (s (k + 1)).1 ((s (k + 1)).2.1 :: (s (k + 1)).2.2) c
    rw [h2 k]
    exact And.intro hadm (fun c hc => hc)
  · intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show ((s (k + 1)).2.1 :: (s (k + 1)).2.2).length = _
      rw [h2 k]
      simpa using ih

/-- Every terminal state has an admissible plan of every length, whose cost is bounded by the
terminal cost. -/
theorem exists_plan_of_mem_Xf (hκ : P.TerminalLaw κ) {x : X} (hx : x ∈ P.Xf) (N : ℕ) :
    ∃ πs : List (X → U), πs.length = N ∧ P.Admissible x πs ∧ P.CostLe x πs (P.Vf x) := by
  induction N with
  | zero => exact ⟨[], rfl, hx, le_rfl⟩
  | succ N ih =>
    obtain ⟨πs, hlen, hadm, hc⟩ := ih
    exact ⟨πs ++ [κ], by simp [hlen], admissible_append hκ.toTerminalSet hadm,
      costLe_append hκ hadm hc⟩

/-- The hypotheses of the closed-loop guarantees can be met together: from every terminal state,
a closed-loop sequence exists that starts with an admissible plan of any given length and of
finite worst-case cost. -/
theorem exists_run_admissible (hκ : P.TerminalLaw κ) (hF : ∀ x u, (P.F x u).Nonempty)
    {x₀ : X} (hx : x₀ ∈ P.Xf) (N : ℕ) :
    ∃ (x : ℕ → X) (π : ℕ → X → U) (r : ℕ → List (X → U)),
      x 0 = x₀ ∧ Run P κ x π r ∧ P.Admissible (x 0) (π 0 :: r 0) ∧
        P.CostLe (x 0) (π 0 :: r 0) (P.Vf x₀) ∧ ∀ k, (π k :: r k).length = N + 1 := by
  obtain ⟨πs, hlen, hadm, hc⟩ := exists_plan_of_mem_Xf hκ hx (N + 1)
  cases πs with
  | nil => simp at hlen
  | cons π₀ r₀ =>
    obtain ⟨x, π, r, hx0, hπ0, hr0, hrun, hlenk⟩ := exists_run hF κ x₀ π₀ r₀
    refine ⟨x, π, r, hx0, hrun, ?_, ?_, ?_⟩
    · rw [hx0, hπ0, hr0]
      exact hadm
    · rw [hx0, hπ0, hr0]
      exact hc
    · intro k
      rw [hlenk k]
      exact hlen

/-! ### Deterministic problems as a special case -/

/-- A deterministic problem as a non-deterministic one with singleton successor sets. -/
def ofProblem (Q : Problem X U) : NDProblem X U where
  F x u := {Q.f x u}
  Z := Q.Z
  Xf := Q.Xf
  ℓ := Q.ℓ
  Vf := Q.Vf

/-- For singleton successor sets, a plan of constant laws is admissible exactly when the plan of
inputs is. -/
theorem admissible_ofProblem (Q : Problem X U) (us : List U) :
    ∀ x : X, (ofProblem Q).Admissible x (us.map fun u _ => u) ↔ Q.Admissible x us := by
  induction us with
  | nil => intro x; exact Iff.rfl
  | cons u us ih =>
    intro x
    constructor
    · rintro ⟨h1, h2⟩
      exact And.intro h1 ((ih _).1 (h2 _ rfl))
    · rintro ⟨h1, h2⟩
      refine And.intro h1 (fun y hy => ?_)
      have hy' : y = Q.f x u := hy
      subst hy'
      exact (ih _).2 h2

/-- For singleton successor sets, `c` bounds the cost of the plan of constant laws exactly when
it bounds the cost of the plan of inputs. -/
theorem costLe_ofProblem (Q : Problem X U) (us : List U) :
    ∀ (x : X) (c : ℝ), (ofProblem Q).CostLe x (us.map fun u _ => u) c ↔ Q.cost x us ≤ c := by
  induction us with
  | nil => intro x c; exact Iff.rfl
  | cons u us ih =>
    intro x c
    constructor
    · rintro ⟨c', h1, h2⟩
      have h3 : (ofProblem Q).CostLe (Q.f x u) (us.map fun u _ => u) c' := h2 _ rfl
      have h4 := (ih (Q.f x u) c').1 h3
      rw [Problem.cost_cons]
      have h5 : Q.ℓ x u + c' ≤ c := h1
      linarith
    · intro h
      rw [Problem.cost_cons] at h
      refine Exists.intro (Q.cost (Q.f x u) us) (And.intro h (fun y hy => ?_))
      have hy' : y = Q.f x u := hy
      subst hy'
      exact (ih (Q.f x u) (Q.cost (Q.f x u) us)).2 le_rfl

/-- The terminal conditions of a deterministic problem are those of the non-deterministic problem
with singleton successor sets. -/
theorem terminalLaw_ofProblem (Q : Problem X U) (κ : X → U) :
    (ofProblem Q).TerminalLaw κ ↔ Q.TerminalLaw κ := by
  constructor
  · intro h
    exact ⟨h.admissible, fun x hx => h.invariant x hx _ rfl,
      fun x hx => h.decrease x hx _ rfl⟩
  · intro h
    refine ⟨⟨h.admissible, ?_⟩, ?_⟩
    · intro x hx y hy
      have hy' : y = Q.f x (κ x) := hy
      subst hy'
      exact h.invariant x hx
    · intro x hx y hy
      have hy' : y = Q.f x (κ x) := hy
      subst hy'
      exact h.decrease x hx

/-! ### Trajectories of a plan

The recursive definitions of `Admissible` and `CostLe` say the same as statements about every
possible trajectory of the plan: `admissible_iff` and `costLe_iff`. -/

/-- `Traj P x πs zs`: the list `zs` is a possible sequence of successors of `x` along the plan
`πs`: every state is a possible successor of the previous one under the law applied to it. -/
def Traj (P : NDProblem X U) : X → List (X → U) → List X → Prop
  | _, [], zs => zs = []
  | _, _ :: _, [] => False
  | x, π :: πs, y :: zs => y ∈ P.F x (π x) ∧ Traj P y πs zs

/-- The cost of a plan along a trajectory: the stage costs plus the terminal cost of the last
state. -/
def trajCost (P : NDProblem X U) : X → List (X → U) → List X → ℝ
  | x, [], _ => P.Vf x
  | x, π :: πs, zs => P.ℓ x (π x) + trajCost P (zs.headD x) πs zs.tail

/-- The constraints hold along a trajectory and its last state is terminal. -/
def TrajOK (P : NDProblem X U) : X → List (X → U) → List X → Prop
  | x, [], _ => x ∈ P.Xf
  | x, π :: πs, zs => (x, π x) ∈ P.Z ∧ TrajOK P (zs.headD x) πs zs.tail

/-- With nonempty successor sets, every plan has a trajectory from every state. -/
theorem exists_traj (hF : ∀ x u, (P.F x u).Nonempty) :
    ∀ (πs : List (X → U)) (x : X), ∃ zs, P.Traj x πs zs := by
  intro πs
  induction πs with
  | nil => intro x; exact ⟨[], rfl⟩
  | cons π πs ih =>
    intro x
    obtain ⟨y, hy⟩ := hF x (π x)
    obtain ⟨zs, hz⟩ := ih y
    exact ⟨y :: zs, And.intro hy hz⟩

/-- `c` bounds the cost of the plan exactly when it bounds the cost along every trajectory. -/
theorem costLe_iff (x : X) (πs : List (X → U)) (c : ℝ) :
    P.CostLe x πs c ↔ ∀ zs, P.Traj x πs zs → P.trajCost x πs zs ≤ c := by
  induction πs generalizing x c with
  | nil =>
    constructor
    · intro h zs _
      exact h
    · intro h
      exact h [] rfl
  | cons π πs ih =>
    constructor
    · rintro ⟨c', h1, h2⟩ zs hz
      cases zs with
      | nil => exact False.elim hz
      | cons y zs =>
        obtain ⟨hy, hz'⟩ := hz
        have h3 := (ih y c').1 (h2 y hy) zs hz'
        show P.ℓ x (π x) + P.trajCost y πs zs ≤ c
        linarith
    · intro h
      refine Exists.intro (c - P.ℓ x (π x)) (And.intro (le_of_eq (by ring)) (fun y hy => ?_))
      refine (ih y _).2 (fun zs hz => ?_)
      have h3 : P.ℓ x (π x) + P.trajCost y πs zs ≤ c := h (y :: zs) (And.intro hy hz)
      show P.trajCost y πs zs ≤ c - P.ℓ x (π x)
      linarith

/-- With nonempty successor sets, a plan is admissible exactly when the constraints hold along
every trajectory and every trajectory ends in the terminal set. -/
theorem admissible_iff (hF : ∀ x u, (P.F x u).Nonempty) (x : X) (πs : List (X → U)) :
    P.Admissible x πs ↔ ∀ zs, P.Traj x πs zs → P.TrajOK x πs zs := by
  induction πs generalizing x with
  | nil =>
    constructor
    · intro h zs _
      exact h
    · intro h
      exact h [] rfl
  | cons π πs ih =>
    constructor
    · rintro ⟨h1, h2⟩ zs hz
      cases zs with
      | nil => exact False.elim hz
      | cons y zs =>
        obtain ⟨hy, hz'⟩ := hz
        exact And.intro h1 ((ih y).1 (h2 y hy) zs hz')
    · intro h
      obtain ⟨y₀, hy₀⟩ := hF x (π x)
      obtain ⟨zs₀, hz₀⟩ := exists_traj hF πs y₀
      have h0 : P.TrajOK x (π :: πs) (y₀ :: zs₀) := h (y₀ :: zs₀) (And.intro hy₀ hz₀)
      refine And.intro h0.1 (fun y hy => (ih y).2 (fun zs hz => ?_))
      have h1 : P.TrajOK x (π :: πs) (y :: zs) := h (y :: zs) (And.intro hy hz)
      exact h1.2

end NDProblem

end LeanMPC
