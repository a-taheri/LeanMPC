module

public import LeanMPCTheorems.Ladder.Rungs
public import Mathlib.Basic.NNReal.Basic

/-!
# Abstract time-invariant control systems (D6.1–D6.3); Lemma 6.0

* D6.1: `MPC.CTSystem` (signals with durations, concatenation, unique splitting, flow,
  constraints, running cost, terminal cost and terminal set).
* D6.2: `CTSystem.admSet` (`A_T(x)`), `CTSystem.J` (`J_T(x,u)`; it does not depend on `T`),
  `CTSystem.value` (`V_T(x)`), `CTSystem.reach` (`R_t`).
* D6.3: `CTSystem.SH` (`SH(T,δ)`; used for `0 < δ ≤ T`) and `CTSystem.Diag` (`Λ_δ(α,β)`).
* Lemma 6.0: `CT.value_add`, `CT.reach_add_subset`, `CT.diag_shift`, `CT.diag_mono`.

Durations are `ℝ≥0`; `T − δ` is the truncated subtraction of `ℝ≥0`, which is
the real difference whenever `δ ≤ T`.
-/

@[expose] public section

open NNReal

namespace MPC

/-- D6.1 (abstract time-invariant control system). Signals form one type with a duration. -/
structure CTSystem (X : Type*) (Sig : Type*) where
  /-- the duration of a signal -/
  dur : Sig → ℝ≥0
  /-- the empty signal -/
  nil : Sig
  /-- concatenation `u ⊕ v` -/
  app : Sig → Sig → Sig
  dur_nil : dur nil = 0
  dur_app : ∀ u v, dur (app u v) = dur u + dur v
  eq_nil : ∀ u, dur u = 0 → u = nil
  split : ∀ w (s t : ℝ≥0), dur w = s + t →
    ∃! p : Sig × Sig, dur p.1 = s ∧ dur p.2 = t ∧ app p.1 p.2 = w
  /-- the state reached after the signal -/
  φ : X → Sig → X
  φ_nil : ∀ x, φ x nil = x
  φ_app : ∀ x u v, φ x (app u v) = φ (φ x u) v
  /-- constraints along the trajectory -/
  adm : X → Sig → Prop
  adm_nil : ∀ x, adm x nil
  adm_app : ∀ x u v, adm x (app u v) ↔ adm x u ∧ adm (φ x u) v
  /-- the running cost -/
  c : X → Sig → ℝ
  c_nil : ∀ x, c x nil = 0
  c_app : ∀ x u v, c x (app u v) = c x u + c (φ x u) v
  /-- the terminal cost -/
  Vf : X → ℝ
  /-- the terminal set -/
  Xf : Set X

namespace CTSystem

variable {X Sig : Type*} (P : CTSystem X Sig)

/-- D6.2: `A_T(x) = { u : dur u = T ∧ adm x u ∧ φ(x,u) ∈ X_f }`. -/
def admSet (T : ℝ≥0) (x : X) : Set Sig :=
  {u | P.dur u = T ∧ P.adm x u ∧ P.φ x u ∈ P.Xf}

/-- D6.2: `J_T(x,u) = c(x,u) + V_f(φ(x,u))` (the same expression for every `T`). -/
def J (x : X) (u : Sig) : ℝ :=
  P.c x u + P.Vf (P.φ x u)

/-- D6.2: `V_T(x) = ⨅_{u ∈ A_T(x)} J_T(x,u) ∈ EReal`. -/
noncomputable def value (T : ℝ≥0) (x : X) : EReal :=
  ⨅ u ∈ P.admSet T x, (P.J x u : EReal)

/-- D6.2: `R_t = { φ(x,u) : dur u = t ∧ adm x u }`. -/
def reach (t : ℝ≥0) : Set X :=
  {y | ∃ x u, P.dur u = t ∧ P.adm x u ∧ P.φ x u = y}

/-- D6.3 (sampled shift property `SH(T,δ)`, for `0 < δ ≤ T`): for all `x` and all `u′, u″` with
`dur u′ = δ`, `dur u″ = T − δ` and `u′ ⊕ u″ ∈ A_T(x)`, and all `η > 0`, there is
`v ∈ A_T(φ(x,u′))` with `J_T(φ(x,u′),v) ≤ J_T(x, u′⊕u″) − c(x,u′) + η`. -/
def SH (T δ : ℝ≥0) : Prop :=
  ∀ x u' u'', P.dur u' = δ → P.dur u'' = T - δ → P.app u' u'' ∈ P.admSet T x →
    ∀ η : ℝ, 0 < η → ∃ v ∈ P.admSet T (P.φ x u'),
      P.J (P.φ x u') v ≤ P.J x (P.app u' u'') - P.c x u' + η

/-- D6.3 (diagonal condition): `Λ_δ(α,β) :⇔ ∀ y ∈ R_β, V_{α+δ}(y) ≤ V_α(y)`. -/
def Diag (δ α β : ℝ≥0) : Prop :=
  ∀ y ∈ P.reach β, P.value (α + δ) y ≤ P.value α y

/-! ### API -/

theorem value_le_J {T : ℝ≥0} {x : X} {u : Sig} (hu : u ∈ P.admSet T x) :
    P.value T x ≤ P.J x u :=
  iInf₂_le u hu

theorem J_app (x : X) (u v : Sig) : P.J x (P.app u v) = P.c x u + P.J (P.φ x u) v := by
  simp only [J, P.c_app, P.φ_app]
  ring

theorem app_mem_admSet {s t : ℝ≥0} {x : X} {u v : Sig} (hu : P.dur u = s) (ha : P.adm x u)
    (hv : v ∈ P.admSet t (P.φ x u)) : P.app u v ∈ P.admSet (s + t) x :=
  ⟨by rw [P.dur_app, hu, hv.1], (P.adm_app x u v).2 ⟨ha, hv.2.1⟩, by rw [P.φ_app]; exact hv.2.2⟩

/-- A signal of duration `s + t` splits into signals of durations `s` and `t`. -/
theorem exists_split {s t : ℝ≥0} {w : Sig} (hw : P.dur w = s + t) :
    ∃ p q, P.dur p = s ∧ P.dur q = t ∧ P.app p q = w :=
  let ⟨⟨p, q⟩, ⟨hp, hq, he⟩, _⟩ := P.split w s t hw
  ⟨p, q, hp, hq, he⟩

/-- `V_T(y) ≤ V_{T'}(y)` as soon as every `u ∈ A_{T'}(y)` is matched by some `v ∈ A_T(y)` with
`J(y,v) ≤ J(y,u)`. -/
theorem value_le_value_of {T T' : ℝ≥0} {y : X}
    (h : ∀ u ∈ P.admSet T' y, ∃ v ∈ P.admSet T y, P.J y v ≤ P.J y u) :
    P.value T y ≤ P.value T' y :=
  le_iInf₂ fun u hu =>
    let ⟨_v, hv, hle⟩ := h u hu
    (P.value_le_J hv).trans (EReal.coe_le_coe_iff.2 hle)

/-- `V_T(y) = ⊤` when `A_T(y) = ∅`. -/
theorem value_eq_top {T : ℝ≥0} {y : X} (h : ∀ u, u ∉ P.admSet T y) : P.value T y = ⊤ :=
  le_antisymm le_top (le_iInf₂ fun u hu => (h u hu).elim)

end CTSystem

/-! ### Lemma 6.0 -/

namespace CT

variable {X Sig : Type*} (P : CTSystem X Sig)

/-- Lemma 6.0(a): `V_{s+t}(x) = ⨅ { c(x,u) + V_t(φ(x,u)) : dur u = s, adm x u }`. -/
theorem value_add (s t : ℝ≥0) (x : X) :
    P.value (s + t) x =
      ⨅ (u : Sig) (_ : P.dur u = s ∧ P.adm x u), ((P.c x u : EReal) + P.value t (P.φ x u)) := by
  apply le_antisymm
  · refine le_iInf₂ fun u hu => ?_
    rw [show P.value t (P.φ x u) = ⨅ w ∈ P.admSet t (P.φ x u), (P.J (P.φ x u) w : EReal) from rfl,
      ereal_coe_add_iInf]
    refine le_iInf fun w => ?_
    rw [ereal_coe_add_iInf]
    refine le_iInf fun hw => ?_
    refine (P.value_le_J (P.app_mem_admSet hu.1 hu.2 hw)).trans (le_of_eq ?_)
    rw [P.J_app, EReal.coe_add]
  · refine le_iInf₂ fun w hw => ?_
    obtain ⟨p, q, hp, hq, rfl⟩ := P.exists_split hw.1
    obtain ⟨hap, haq⟩ := (P.adm_app x p q).1 hw.2.1
    have hq' : q ∈ P.admSet t (P.φ x p) := ⟨hq, haq, by rw [← P.φ_app]; exact hw.2.2⟩
    refine (iInf₂_le p ⟨hp, hap⟩).trans ?_
    rw [P.J_app, EReal.coe_add]
    exact add_le_add le_rfl (P.value_le_J hq')

/-- Lemma 6.0(b): `R_{s+t} ⊆ R_t`. -/
theorem reach_add_subset (s t : ℝ≥0) : P.reach (s + t) ⊆ P.reach t := by
  rintro y ⟨x, w, hw, ha, rfl⟩
  obtain ⟨p, q, hp, hq, rfl⟩ := P.exists_split hw
  obtain ⟨hap, haq⟩ := (P.adm_app x p q).1 ha
  exact ⟨P.φ x p, q, hq, haq, (P.φ_app x p q).symm⟩

theorem reach_anti {s t : ℝ≥0} (h : s ≤ t) : P.reach t ⊆ P.reach s := by
  have := reach_add_subset P (t - s) s
  rwa [tsub_add_cancel_of_le h] at this

/-- Lemma 6.0(c): `Λ_δ(α,β) ⇒ Λ_δ(α+γ, β−γ)` for `0 ≤ γ ≤ β`. -/
theorem diag_shift {δ α β γ : ℝ≥0} (hγ : γ ≤ β) (h : P.Diag δ α β) :
    P.Diag δ (α + γ) (β - γ) := by
  rintro y ⟨x, w, hw, ha, rfl⟩
  rw [show α + γ + δ = γ + (α + δ) by ring, show α + γ = γ + α by ring, value_add, value_add]
  refine iInf₂_mono fun u hu => add_le_add le_rfl (h _ ?_)
  refine ⟨x, P.app w u, ?_, (P.adm_app x w u).2 ⟨ha, hu.2⟩, P.φ_app x w u⟩
  rw [P.dur_app, hw, hu.1, tsub_add_cancel_of_le hγ]

/-- Lemma 6.0(c): `Λ_δ(α,β) ⇒ Λ_δ(α,β′)` for `β′ ≥ β`. -/
theorem diag_mono {δ α β β' : ℝ≥0} (hβ : β ≤ β') (h : P.Diag δ α β) : P.Diag δ α β' :=
  fun y hy => h y (reach_anti P hβ hy)

end CT

end MPC
