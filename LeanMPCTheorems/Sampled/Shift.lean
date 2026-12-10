module

public import LeanMPCTheorems.Sampled.System

/-!
# Theorems 6.1–6.3 and 6.5 (sampled shift property)

* 6.1: `CT.sh_iff` — `SH(T,δ) ⇔ ∀ y ∈ R_δ, V_T(y) ≤ V_{T−δ}(y)`, i.e. `Λ_δ(T−δ, δ)`.
* 6.2: `CT.sh_mono`; 6.3: `CT.sh_mul`; 6.5: `CT.sh_of_terminal`.

Every statement assumes `0 < δ ≤ T`.
-/

@[expose] public section

open NNReal

namespace MPC

namespace CT

variable {X Sig : Type*} (P : CTSystem X Sig)

/-- Theorem 6.1: for `0 < δ ≤ T`, `SH(T,δ) ⇔ ∀ y ∈ R_δ, V_T(y) ≤ V_{T−δ}(y)`, i.e.
`SH(T,δ) ⇔ Λ_δ(T−δ, δ)`. -/
theorem sh_iff (T δ : ℝ≥0) (_hδ : 0 < δ) (hδT : δ ≤ T) :
    (P.SH T δ ↔ ∀ y ∈ P.reach δ, P.value T y ≤ P.value (T - δ) y) ∧
      (P.SH T δ ↔ P.Diag δ (T - δ) δ) := by
  have h1 : P.SH T δ ↔ ∀ y ∈ P.reach δ, P.value T y ≤ P.value (T - δ) y := by
    constructor
    · rintro hSH y ⟨x, u', hd', ha', rfl⟩
      refine le_iInf₂ fun u'' hu'' => ereal_le_of_forall_pos_le_add fun η hη => ?_
      have happ : P.app u' u'' ∈ P.admSet T x := by
        have := P.app_mem_admSet hd' ha' hu''
        rwa [add_tsub_cancel_of_le hδT] at this
      obtain ⟨v, hv, hle⟩ := hSH x u' u'' hd' hu''.1 happ η hη
      refine (P.value_le_J hv).trans (EReal.coe_le_coe_iff.2 ?_)
      rw [P.J_app] at hle
      linarith
    · intro h x u' u'' hd' hd'' happ η hη
      obtain ⟨ha1, ha2⟩ := (P.adm_app x u' u'').1 happ.2.1
      have hu'' : u'' ∈ P.admSet (T - δ) (P.φ x u') :=
        ⟨hd'', ha2, by rw [← P.φ_app]; exact happ.2.2⟩
      have hlt : P.value T (P.φ x u') < ((P.J (P.φ x u') u'' + η : ℝ) : EReal) :=
        lt_of_le_of_lt ((h _ ⟨x, u', hd', ha1, rfl⟩).trans (P.value_le_J hu''))
          (EReal.coe_lt_coe_iff.2 (by linarith))
      obtain ⟨v, hv, hvlt⟩ := exists_lt_of_biInf_lt hlt
      refine ⟨v, hv, ?_⟩
      rw [P.J_app]
      have := EReal.coe_lt_coe_iff.1 hvlt
      linarith
  refine ⟨h1, h1.trans ?_⟩
  unfold CTSystem.Diag
  rw [tsub_add_cancel_of_le hδT]

/-- Theorem 6.2: for `0 < δ ≤ T ≤ T′`, `SH(T,δ) ⇒ SH(T′,δ)`. -/
theorem sh_mono (T T' δ : ℝ≥0) (hδ : 0 < δ) (hδT : δ ≤ T) (hTT' : T ≤ T') (h : P.SH T δ) :
    P.SH T' δ := by
  rw [(sh_iff P T δ hδ hδT).2] at h
  rw [(sh_iff P T' δ hδ (hδT.trans hTT')).2]
  have h' := diag_shift P (γ := T' - T) le_add_self (diag_mono P (β' := δ + (T' - T)) le_self_add h)
  rwa [add_tsub_cancel_right, show T - δ + (T' - T) = T' - δ by
    rw [← tsub_add_tsub_cancel hTT' hδT, add_comm]] at h'

/-- Theorem 6.3: for `0 < δ ≤ T` and every integer `k ≥ 1`, `SH(T,δ) ⇒ SH(T + (k−1)δ, kδ)`. -/
theorem sh_mul (T δ : ℝ≥0) (k : ℕ) (hδ : 0 < δ) (hδT : δ ≤ T) (hk : 1 ≤ k) (h : P.SH T δ) :
    P.SH (T + ((k : ℝ≥0) - 1) * δ) (k * δ) := by
  have hk' : (1 : ℝ≥0) ≤ k := by exact_mod_cast hk
  have hkδ : (k : ℝ≥0) * δ = δ + ((k : ℝ≥0) - 1) * δ := by
    rw [tsub_mul, one_mul, add_tsub_cancel_of_le (by simpa using mul_le_mul_of_nonneg_right hk' δ.2)]
  have hle : (k : ℝ≥0) * δ ≤ T + ((k : ℝ≥0) - 1) * δ := by
    rw [hkδ]; exact add_le_add hδT le_rfl
  have hsub : T + ((k : ℝ≥0) - 1) * δ - k * δ = T - δ := by
    rw [hkδ, add_tsub_add_eq_tsub_right]
  have hpos : 0 < (k : ℝ≥0) * δ := mul_pos (by exact_mod_cast hk) hδ
  rw [(sh_iff P T δ hδ hδT).2] at h
  refine (sh_iff P _ _ hpos hle).1.2 fun y hy => ?_
  rw [hsub]
  -- `V_{T−δ+jδ}(y) ≤ V_{T−δ}(y)` for `j ≤ k`
  have hmono := diag_mono P (β' := k * δ) (by simpa using mul_le_mul_of_nonneg_right hk' δ.2) h
  have step : ∀ j : ℕ, j < k → P.value (T - δ + (j + 1) * δ) y ≤ P.value (T - δ + j * δ) y := by
    intro j hj
    have hjk : (j : ℝ≥0) * δ ≤ k * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj.le) δ.2
    have hd := diag_shift P (γ := j * δ) hjk hmono
    have := hd y (reach_anti P tsub_le_self hy)
    rwa [show T - δ + j * δ + δ = T - δ + (j + 1) * δ by ring] at this
  have chain : ∀ j : ℕ, j ≤ k → P.value (T - δ + j * δ) y ≤ P.value (T - δ) y := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      exact (by exact_mod_cast step j (by omega) : P.value (T - δ + ((j + 1 : ℕ) : ℝ≥0) * δ) y ≤
        P.value (T - δ + j * δ) y).trans (ih (by omega))
  have hfin := chain k le_rfl
  rwa [show T - δ + (k : ℝ≥0) * δ = T + ((k : ℝ≥0) - 1) * δ by
    rw [hkδ, ← add_assoc, tsub_add_cancel_of_le hδT]] at hfin

/-- Theorem 6.5: for `0 < δ ≤ T`, if `V_δ(y) ≤ V_0(y)` for every `y ∈ R_T`, then `SH(T,δ)`. -/
theorem sh_of_terminal (T δ : ℝ≥0) (hδ : 0 < δ) (hδT : δ ≤ T)
    (h : ∀ y ∈ P.reach T, P.value δ y ≤ P.value 0 y) : P.SH T δ := by
  have h0 : P.Diag δ 0 T := fun y hy => by rw [zero_add]; exact h y hy
  have h1 := diag_shift P (γ := T - δ) tsub_le_self h0
  rw [zero_add, tsub_tsub_cancel_of_le hδT] at h1
  exact (sh_iff P T δ hδ hδT).2.2 h1

end CT

end MPC
