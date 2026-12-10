module

public import LeanMPCTheorems.Ladder.Rungs
public import Mathlib.Data.EReal.Operations

/-!
# D4 and Lemma 4.0: robust problems, feedback policies, worst-case cost

* D4: `MPC.RobustProblem`, the feedback policies `MPC.RobustProblem.Policy`, the worst-case cost
  `MPC.RobustProblem.Policy.J`, the first input `MPC.RobustProblem.Policy.firstInput`, the value
  `MPC.RobustProblem.value` (V^r_N), the feasible set `MPC.RobustProblem.feasible` (X^r_N),
  `MPC.RobustProblem.Succ`, `MPC.RobustProblem.Rr` (R^r), and the conditions
  `MPC.RobustProblem.RS` (RS_N), `MPC.RobustProblem.SigmaCond` (Σ_N),
  `MPC.RobustProblem.Pointwise` (P_N), `MPC.RobustProblem.RSF` (RSF_N), and
  `MPC.RobustProblem.IsDisturbanceRule`.
* D4, "every policy has J > −∞": `MPC.RobustProblem.Policy.bot_lt_J`.
* Lemma 4.0 (robust Bellman): `MPC.Robust.value_succ`.

`N ≥ 1` is the instance `[NeZero N]` (as for `S_N`, D0.5). Every policy of horizon `N ≥ 1` is a
node; "every `π = node u σ`" is written as "every `π`" with `u = π.firstInput`
(`Policy.exists_eq_node`, `MPC.Robust.rs_succ_iff`).
-/

@[expose] public section

universe u v w

namespace MPC

/-- D4 (robust problem): dynamics `f : X → U → W → X` with disturbance sets `W(x,u)`, nonempty
for `(x,u) ∈ Z`, stage cost `ℓ`, terminal cost `V_f` and terminal set `X_f`. -/
structure RobustProblem (X : Type u) (U : Type v) (W : Type w) where
  /-- dynamics -/
  f : X → U → W → X
  /-- state–input constraint set -/
  Z : Set (X × U)
  /-- disturbance set `W(x,u)` -/
  Wd : X → U → Set W
  /-- the disturbance set of an admissible pair is nonempty -/
  Wne : ∀ x u, (x, u) ∈ Z → (Wd x u).Nonempty
  /-- stage cost -/
  ℓ : X → U → ℝ
  /-- terminal cost -/
  Vf : X → ℝ
  /-- terminal set -/
  Xf : Set X

namespace RobustProblem

variable {X : Type u} {U : Type v} {W : Type w}

/-- D4 (feedback policies): a policy of horizon `0` at `x` is a leaf (`x ∈ X_f`); a policy of
horizon `N + 1` at `x` is an input `u` with `(x,u) ∈ Z` and, for every disturbance
`w ∈ W(x,u)`, a policy of horizon `N` at `f(x,u,w)`. -/
inductive Policy (P : RobustProblem X U W) : ℕ → X → Type (max u v w)
  | leaf {x : X} (hx : x ∈ P.Xf) : Policy P 0 x
  | node {N : ℕ} {x : X} (u : U) (hu : (x, u) ∈ P.Z)
      (σ : ∀ w, w ∈ P.Wd x u → Policy P N (P.f x u w)) : Policy P (N + 1) x

namespace Policy

variable {P : RobustProblem X U W}

/-- D4 (worst-case cost) `J : Policy N x → EReal`: `J(leaf) = V_f(x)` and
`J(node u σ) = ℓ(x,u) + ⨆_{w ∈ W(x,u)} J(σ w)`. -/
noncomputable def J : {N : ℕ} → {x : X} → P.Policy N x → EReal
  | _, x, leaf _ => (P.Vf x : EReal)
  | _, x, node u _ σ => (P.ℓ x u : EReal) + ⨆ (w : W) (hw : w ∈ P.Wd x u), J (σ w hw)

/-- D4: the first input of a policy `π = node u σ` of horizon `N ≥ 1` is `u`. -/
def firstInput : {N : ℕ} → {x : X} → P.Policy N x → [NeZero N] → U
  | _, _, node u _ _, _ => u
  | _, _, leaf _, h => absurd rfl h.out

@[simp]
theorem J_leaf {x : X} (hx : x ∈ P.Xf) : (leaf hx : P.Policy 0 x).J = P.Vf x :=
  rfl

@[simp]
theorem J_node {N : ℕ} {x : X} (u : U) (hu : (x, u) ∈ P.Z)
    (σ : ∀ w, w ∈ P.Wd x u → P.Policy N (P.f x u w)) :
    (node u hu σ).J = (P.ℓ x u : EReal) + ⨆ (w : W) (hw : w ∈ P.Wd x u), (σ w hw).J :=
  rfl

@[simp]
theorem firstInput_node {N : ℕ} {x : X} (u : U) (hu : (x, u) ∈ P.Z)
    (σ : ∀ w, w ∈ P.Wd x u → P.Policy N (P.f x u w)) : (node u hu σ).firstInput = u :=
  rfl

/-- The first input of a policy is admissible at its initial state. -/
theorem firstInput_mem {N : ℕ} [NeZero N] {x : X} (π : P.Policy N x) :
    (x, π.firstInput) ∈ P.Z := by
  cases π with
  | leaf _ => exact absurd rfl (NeZero.ne 0)
  | node u hu σ => exact hu

/-- Every policy of horizon `N + 1` is a node whose input is its first input. -/
theorem exists_eq_node {N : ℕ} {x : X} (π : P.Policy (N + 1) x) :
    ∃ (hu : (x, π.firstInput) ∈ P.Z)
      (σ : ∀ w, w ∈ P.Wd x π.firstInput → P.Policy N (P.f x π.firstInput w)),
      π = node π.firstInput hu σ := by
  cases π with
  | node u hu σ => exact ⟨hu, σ, rfl⟩

/-- D4: every policy has `J > −∞`. -/
theorem bot_lt_J {N : ℕ} {x : X} (π : P.Policy N x) : ⊥ < π.J := by
  induction π with
  | leaf hx => exact EReal.bot_lt_coe _
  | node u hu σ ih =>
    rw [J_node]
    obtain ⟨w₀, hw₀⟩ := P.Wne _ u hu
    have hS : ⊥ < ⨆ (w : W) (hw : w ∈ P.Wd _ u), (σ w hw).J :=
      lt_of_lt_of_le (ih w₀ hw₀) (le_iSup₂ (f := fun w hw => (σ w hw).J) w₀ hw₀)
    exact bot_lt_iff_ne_bot.2 (EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hS.ne'⟩)

/-- With `ℓ ≥ 0` and `V_f ≥ 0`, every policy has `J ≥ 0`. -/
theorem J_nonneg (hℓ : ∀ x u, 0 ≤ P.ℓ x u) (hVf : ∀ x, 0 ≤ P.Vf x) {N : ℕ} {x : X}
    (π : P.Policy N x) : 0 ≤ π.J := by
  induction π with
  | leaf hx => exact EReal.coe_nonneg.2 (hVf _)
  | node u hu σ ih =>
    rw [J_node]
    obtain ⟨w₀, hw₀⟩ := P.Wne _ u hu
    exact add_nonneg (EReal.coe_nonneg.2 (hℓ _ _))
      ((ih w₀ hw₀).trans (le_iSup₂ (f := fun w hw => (σ w hw).J) w₀ hw₀))

/-- With `ℓ ≡ 0` and `V_f ≡ 0`, every policy has `J = 0`. -/
theorem J_eq_zero (hℓ : ∀ x u, P.ℓ x u = 0) (hVf : ∀ x, P.Vf x = 0) {N : ℕ} {x : X}
    (π : P.Policy N x) : π.J = 0 := by
  induction π with
  | leaf hx =>
    rw [J_leaf, hVf]
    rfl
  | node u hu σ ih =>
    rw [J_node, hℓ, EReal.coe_zero, zero_add]
    simp only [ih]
    exact biSup_const (P.Wne _ u hu)

end Policy

variable (P : RobustProblem X U W)

/-- D4: `V^r_N(x) = ⨅_{π : Policy N x} J(π)`. -/
noncomputable def value (N : ℕ) (x : X) : EReal :=
  ⨅ π : P.Policy N x, π.J

/-- D4: `X^r_N = { x : Policy N x is nonempty }`. -/
def feasible (N : ℕ) : Set X :=
  {x | Nonempty (P.Policy N x)}

/-- D4: `Succ(x,u) = { f(x,u,w) : w ∈ W(x,u) }`. -/
def Succ (x : X) (u : U) : Set X :=
  P.f x u '' P.Wd x u

/-- D4: `R^r = ⋃_{(x,u) ∈ Z} Succ(x,u)`. -/
def Rr : Set X :=
  ⋃ p ∈ P.Z, P.Succ p.1 p.2

/-- D4 (`RS_N`, `N ≥ 1`): for every `x`, every `π = node u σ ∈ Policy N x` with `J(π) < ⊤`,
every `w ∈ W(x,u)` and every `δ > 0`, there is `π′ ∈ Policy N (f(x,u,w))` with
`J(π′) ≤ J(π) − ℓ(x,u) + δ`. Here `u` is the first input of `π`. -/
def RS (N : ℕ) [NeZero N] : Prop :=
  ∀ (x : X) (π : P.Policy N x), π.J < ⊤ → ∀ w ∈ P.Wd x π.firstInput, ∀ δ : ℝ, 0 < δ →
    ∃ π' : P.Policy N (P.f x π.firstInput w),
      π'.J ≤ π.J - (P.ℓ x π.firstInput : EReal) + (δ : EReal)

/-- D4 (`Σ_N`, `N ≥ 1`):
`∀ (x,u) ∈ Z, ⨆_{w ∈ W(x,u)} V^r_N(f(x,u,w)) ≤ ⨆_{w ∈ W(x,u)} V^r_{N−1}(f(x,u,w))`. -/
def SigmaCond (N : ℕ) [NeZero N] : Prop :=
  ∀ x u, (x, u) ∈ P.Z →
    ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value N (P.f x u w) ≤
      ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value (N - 1) (P.f x u w)

/-- D4 (`P_N`, `N ≥ 1`): `∀ y ∈ R^r, V^r_N(y) ≤ V^r_{N−1}(y)`. -/
def Pointwise (N : ℕ) [NeZero N] : Prop :=
  ∀ y ∈ P.Rr, P.value N y ≤ P.value (N - 1) y

/-- D4 (`RSF_N`, `N ≥ 1`): `∀ (x,u) ∈ Z, Succ(x,u) ⊆ X^r_{N−1} ⇒ Succ(x,u) ⊆ X^r_N`. -/
def RSF (N : ℕ) [NeZero N] : Prop :=
  ∀ x u, (x, u) ∈ P.Z → P.Succ x u ⊆ P.feasible (N - 1) → P.Succ x u ⊆ P.feasible N

/-- D4: a disturbance rule is `ω : ℕ → X → U → W` with `ω_k(x,u) ∈ W(x,u)` whenever
`(x,u) ∈ Z`. -/
def IsDisturbanceRule (ω : ℕ → X → U → W) : Prop :=
  ∀ k x u, (x, u) ∈ P.Z → ω k x u ∈ P.Wd x u

/-! ### API -/

theorem value_le_J {N : ℕ} {x : X} (π : P.Policy N x) : P.value N x ≤ π.J :=
  iInf_le _ π

theorem le_value_iff {N : ℕ} {x : X} {a : EReal} :
    a ≤ P.value N x ↔ ∀ π : P.Policy N x, a ≤ π.J :=
  le_iInf_iff

theorem value_zero_of_mem {x : X} (hx : x ∈ P.Xf) : P.value 0 x = P.Vf x :=
  le_antisymm (P.value_le_J (Policy.leaf hx)) (P.le_value_iff.2 fun π => by
    cases π
    exact le_rfl)

theorem value_zero_of_notMem {x : X} (hx : x ∉ P.Xf) : P.value 0 x = ⊤ :=
  eq_top_iff.2 (P.le_value_iff.2 fun π => by
    cases π with
    | leaf h => exact absurd h hx)

/-- Without policies the value is `⊤` (an infimum over the empty set). -/
theorem value_eq_top_of_notMem {N : ℕ} {x : X} (hx : x ∉ P.feasible N) : P.value N x = ⊤ :=
  eq_top_iff.2 (P.le_value_iff.2 fun π => absurd ⟨π⟩ hx)

theorem mem_feasible_of_value_lt_top {N : ℕ} {x : X} (h : P.value N x < ⊤) :
    x ∈ P.feasible N := by
  by_contra hx
  exact h.ne (P.value_eq_top_of_notMem hx)

theorem mem_Succ {x : X} {u : U} {w : W} (hw : w ∈ P.Wd x u) : P.f x u w ∈ P.Succ x u :=
  ⟨w, hw, rfl⟩

theorem mem_Rr {x : X} {u : U} {w : W} (hu : (x, u) ∈ P.Z) (hw : w ∈ P.Wd x u) :
    P.f x u w ∈ P.Rr :=
  Set.mem_iUnion₂.2 ⟨(x, u), hu, P.mem_Succ hw⟩

/-- Choice of a family of policies below a bound: if every `V^r_M(f(x,u,w))`, `w ∈ W(x,u)`, is
`< r`, then some `σ` has `J(σ w) < r` for every `w`. -/
theorem exists_family_lt {M : ℕ} {x : X} {u : U} {r : EReal}
    (h : ∀ w ∈ P.Wd x u, P.value M (P.f x u w) < r) :
    ∃ σ : ∀ w, w ∈ P.Wd x u → P.Policy M (P.f x u w), ∀ w hw, (σ w hw).J < r := by
  have hex : ∀ w (hw : w ∈ P.Wd x u), ∃ π : P.Policy M (P.f x u w), π.J < r :=
    fun w hw => iInf_lt_iff.1 (h w hw)
  choose σ hσ using hex
  exact ⟨σ, hσ⟩

end RobustProblem

/-! ### `EReal` helpers -/

/-- In `EReal`: if `y ≤ r` for every real `r > S`, then `y ≤ S`. -/
theorem ereal_le_of_forall_real_gt {y S : EReal} (h : ∀ r : ℝ, S < r → y ≤ r) : y ≤ S := by
  by_contra hlt
  obtain ⟨r, hSr, hry⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
  exact absurd (h r hSr) (not_le.2 hry)

/-- In `EReal`: if `a ≤ c + r` for every real `r > S` (`c` real), then `a ≤ c + S`. -/
theorem ereal_le_coe_add_of_forall_gt {a S : EReal} {c : ℝ}
    (h : ∀ r : ℝ, S < r → a ≤ (c : EReal) + r) : a ≤ (c : EReal) + S := by
  have cancel : ∀ y : EReal, ((-c : ℝ) : EReal) + ((c : EReal) + y) = y := fun y => by
    rw [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add]
  have key : ((-c : ℝ) : EReal) + a ≤ S := ereal_le_of_forall_real_gt fun r hr => by
    have h' := add_le_add (le_refl ((-c : ℝ) : EReal)) (h r hr)
    rwa [cancel] at h'
  calc a = (c : EReal) + (((-c : ℝ) : EReal) + a) := by
        rw [← add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add]
    _ ≤ (c : EReal) + S := add_le_add le_rfl key

/-- For reals, `a − b + c` computed in `EReal` is the real `a − b + c`. -/
theorem ereal_coe_sub_add (a b c : ℝ) :
    (a : EReal) - (b : EReal) + (c : EReal) = ((a - b + c : ℝ) : EReal) := by
  rw [EReal.coe_add, EReal.coe_sub]

/-- Monotonicity of `y ↦ y − c + d` in `EReal`. -/
theorem ereal_sub_add_le_sub_add {a b : EReal} (h : a ≤ b) (c d : ℝ) :
    a - (c : EReal) + (d : EReal) ≤ b - (c : EReal) + (d : EReal) :=
  add_le_add (EReal.sub_le_sub h le_rfl) le_rfl

namespace Robust

variable {X : Type u} {U : Type v} {W : Type w}

/-- Lemma 4.0 (robust Bellman):
`V^r_{N+1}(x) = ⨅_{u : (x,u) ∈ Z} (ℓ(x,u) + ⨆_{w ∈ W(x,u)} V^r_N(f(x,u,w)))`. -/
theorem value_succ (P : RobustProblem X U W) (N : ℕ) (x : X) :
    P.value (N + 1) x = ⨅ (u : U) (_ : (x, u) ∈ P.Z),
      ((P.ℓ x u : EReal) + ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value N (P.f x u w)) := by
  apply le_antisymm
  · refine le_iInf₂ fun u hu => ereal_le_coe_add_of_forall_gt fun r hr => ?_
    obtain ⟨σ, hσ⟩ := P.exists_family_lt (M := N) (r := (r : EReal)) fun w hw =>
      lt_of_le_of_lt (le_iSup₂ (f := fun w (_ : w ∈ P.Wd x u) => P.value N (P.f x u w)) w hw) hr
    calc P.value (N + 1) x ≤ (RobustProblem.Policy.node u hu σ).J := P.value_le_J _
      _ = (P.ℓ x u : EReal) + ⨆ (w : W) (hw : w ∈ P.Wd x u), (σ w hw).J := rfl
      _ ≤ (P.ℓ x u : EReal) + r := add_le_add le_rfl (iSup₂_le fun w hw => (hσ w hw).le)
  · refine P.le_value_iff.2 fun π => ?_
    cases π with
    | node u hu σ =>
      calc ⨅ (u' : U) (_ : (x, u') ∈ P.Z),
            ((P.ℓ x u' : EReal) + ⨆ (w : W) (_ : w ∈ P.Wd x u'), P.value N (P.f x u' w))
          ≤ (P.ℓ x u : EReal) + ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value N (P.f x u w) :=
            iInf₂_le u hu
        _ ≤ (P.ℓ x u : EReal) + ⨆ (w : W) (hw : w ∈ P.Wd x u), (σ w hw).J :=
            add_le_add le_rfl (iSup₂_mono fun w hw => P.value_le_J (σ w hw))
        _ = (RobustProblem.Policy.node u hu σ).J := rfl

end Robust

end MPC
