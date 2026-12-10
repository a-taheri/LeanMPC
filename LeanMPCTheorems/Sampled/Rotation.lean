module

public import LeanMPCTheorems.Sampled.Shift
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The rotation example ROT(ε, a, cost) (D6.4); Theorem 6.4

* D6.4: signals `Rot.Signal ε` (measurable `u : ℝ → ℝ` with `|u| ≤ ε`, vanishing outside
  `[0, t)`), concatenation `Rot.app`, the flow `φ(z,u) = exp(2πi(t + ∫u))·z` (`Rot.flow`, by its
  explicit formula), the sector `X_f`
  (`Rot.sector`), the two costs (`Rot.Cost`), the system `Rot.system ε a hε cost`, and the
  constants `T_c` (`Rot.Tc`) and `D_ε` (`Rot.D`).
* Theorem 6.4: `Rot.sh_nat` (a), `Rot.not_sh` (b), `Rot.sh_iff` (c).

`e θ = exp(2πiθ)` is the complex exponential.
-/

@[expose] public section

open NNReal MeasureTheory Set

namespace MPC

namespace Rot

/-! ### Signals -/

/-- D6.4: a signal of duration `t = dur`: a measurable `u : ℝ → ℝ` with `|u(τ)| ≤ ε` for all `τ`
and `u(τ) = 0` for `τ ∉ [0,t)`. -/
structure Signal (ε : ℝ) where
  /-- the duration `t` -/
  dur : ℝ≥0
  /-- the input `u : ℝ → ℝ` -/
  u : ℝ → ℝ
  meas : Measurable u
  bound : ∀ τ, |u τ| ≤ ε
  supp : ∀ τ, τ ∉ Ico (0 : ℝ) dur → u τ = 0

variable {ε : ℝ}

theorem Signal.ext' {s t : Signal ε} (h1 : s.dur = t.dur) (h2 : s.u = t.u) : s = t := by
  cases s
  cases t
  cases h1
  cases h2
  rfl

/-- D6.4: concatenation, `(u ⊕ v)(τ) = u(τ)` for `τ < dur u` and `v(τ − dur u)` otherwise. -/
noncomputable def app (s t : Signal ε) : Signal ε where
  dur := s.dur + t.dur
  u τ := if τ < s.dur then s.u τ else t.u (τ - s.dur)
  meas := Measurable.ite measurableSet_Iio s.meas (t.meas.comp (measurable_id.sub_const _))
  bound τ := by
    split_ifs
    · exact s.bound τ
    · exact t.bound _
  supp τ hτ := by
    have hs := NNReal.coe_nonneg s.dur
    have ht := NNReal.coe_nonneg t.dur
    rw [mem_Ico, NNReal.coe_add] at hτ
    split_ifs with h
    · exact s.supp τ fun hm => hτ ⟨hm.1, by linarith [hm.2]⟩
    · have h' := not_lt.1 h
      exact t.supp _ fun hm => hτ ⟨by linarith, by linarith [hm.2]⟩

/-- The empty signal (duration `0`). -/
def nil (hε : 0 ≤ ε) : Signal ε where
  dur := 0
  u _ := 0
  meas := measurable_const
  bound _ := by simpa using hε
  supp _ _ := rfl

/-- The constant signal `c` on `[0, d)`. -/
noncomputable def const (d : ℝ≥0) (c : ℝ) (hc : |c| ≤ ε) : Signal ε where
  dur := d
  u := (Ico (0 : ℝ) d).indicator fun _ => c
  meas := measurable_const.indicator measurableSet_Ico
  bound τ := by
    by_cases h : τ ∈ Ico (0 : ℝ) d
    · rw [indicator_of_mem h]
      exact hc
    · rw [indicator_of_notMem h, abs_zero]
      exact (abs_nonneg c).trans hc
  supp _ h := indicator_of_notMem h _

/-- The first part of a split: `w` on `[0, s)`. -/
noncomputable def left (w : Signal ε) (s : ℝ≥0) : Signal ε where
  dur := s
  u τ := if τ < s then w.u τ else 0
  meas := Measurable.ite measurableSet_Iio w.meas measurable_const
  bound τ := by
    split_ifs
    · exact w.bound τ
    · simpa using (abs_nonneg _).trans (w.bound τ)
  supp τ h := by
    split_ifs with h'
    · exact w.supp τ fun hm => h ⟨hm.1, h'⟩
    · rfl

/-- The second part of a split: `τ ↦ w(τ + s)` on `[0, t)`. -/
noncomputable def right (w : Signal ε) (s t : ℝ≥0) (hw : w.dur = s + t) : Signal ε where
  dur := t
  u τ := if 0 ≤ τ then w.u (τ + s) else 0
  meas := Measurable.ite measurableSet_Ici (w.meas.comp (measurable_id.add_const _))
    measurable_const
  bound τ := by
    split_ifs
    · exact w.bound _
    · simpa using (abs_nonneg _).trans (w.bound τ)
  supp τ h := by
    split_ifs with h0
    · refine w.supp _ fun hm => h ⟨h0, ?_⟩
      have := hm.2
      rw [hw, NNReal.coe_add] at this
      linarith
    · rfl

theorem app_u (s t : Signal ε) (τ : ℝ) : (app s t).u τ = s.u τ + t.u (τ - s.dur) := by
  show (if τ < s.dur then s.u τ else t.u (τ - s.dur)) = _
  split_ifs with h
  · rw [t.supp (τ - s.dur) fun hm => by linarith [hm.1], add_zero]
  · rw [s.supp τ fun hm => h hm.2, zero_add]

theorem app_u_sq (s t : Signal ε) (τ : ℝ) :
    (app s t).u τ ^ 2 = s.u τ ^ 2 + t.u (τ - s.dur) ^ 2 := by
  rw [app_u]
  by_cases h : τ < s.dur
  · rw [t.supp (τ - s.dur) fun hm => by linarith [hm.1]]
    ring
  · rw [s.supp τ fun hm => h hm.2]
    ring

/-! ### Integrals -/

theorem integrable_ind (d : ℝ≥0) (c : ℝ) : Integrable ((Ico (0 : ℝ) d).indicator fun _ => c) :=
  (integrable_indicator_iff measurableSet_Ico).2
    (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))

theorem integral_ind (d : ℝ≥0) (c : ℝ) :
    ∫ τ, (Ico (0 : ℝ) d).indicator (fun _ => c) τ = d * c := by
  rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, Measure.real,
    Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (NNReal.coe_nonneg d)]

theorem Signal.norm_le (s : Signal ε) (τ : ℝ) :
    ‖s.u τ‖ ≤ (Ico (0 : ℝ) s.dur).indicator (fun _ => ε) τ := by
  by_cases h : τ ∈ Ico (0 : ℝ) s.dur
  · rw [indicator_of_mem h, Real.norm_eq_abs]
    exact s.bound τ
  · rw [indicator_of_notMem h, s.supp τ h, norm_zero]

theorem Signal.integrable (s : Signal ε) : Integrable s.u :=
  (integrable_ind s.dur ε).mono' s.meas.aestronglyMeasurable (ae_of_all _ s.norm_le)

theorem Signal.integrable_sq (s : Signal ε) : Integrable fun τ => s.u τ ^ 2 :=
  (integrable_ind s.dur (ε ^ 2)).mono' (s.meas.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun τ => by
      by_cases h : τ ∈ Ico (0 : ℝ) s.dur
      · rw [indicator_of_mem h, Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (s.bound τ) 2
      · rw [indicator_of_notMem h, s.supp τ h]
        simp)

/-- `|∫u| ≤ ε t` for a signal of duration `t`. -/
theorem Signal.abs_integral_le (s : Signal ε) : |∫ τ, s.u τ| ≤ ε * s.dur := by
  have := norm_integral_le_of_norm_le (integrable_ind s.dur ε) (ae_of_all _ s.norm_le)
  rw [integral_ind, Real.norm_eq_abs] at this
  linarith

theorem integral_app (s t : Signal ε) : ∫ τ, (app s t).u τ = (∫ τ, s.u τ) + ∫ τ, t.u τ := by
  simp_rw [app_u]
  rw [integral_add s.integrable (t.integrable.comp_sub_right _),
    integral_sub_right_eq_self t.u]

theorem integral_sq_app (s t : Signal ε) :
    ∫ τ, (app s t).u τ ^ 2 = (∫ τ, s.u τ ^ 2) + ∫ τ, t.u τ ^ 2 := by
  simp_rw [app_u_sq]
  rw [integral_add s.integrable_sq (t.integrable_sq.comp_sub_right _),
    integral_sub_right_eq_self (fun x => t.u x ^ 2)]

theorem integral_const (d : ℝ≥0) (c : ℝ) (hc : |c| ≤ ε) :
    ∫ τ, (const d c hc).u τ = d * c :=
  integral_ind d c

/-! ### The exponential `e θ = exp(2πiθ)` and the sector -/

/-- `e θ = exp(2πiθ)`. -/
noncomputable def e (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * θ)

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_int (k : ℤ) : e k = 1 := by
  unfold e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = k * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

theorem e_zero : e 0 = 1 := by
  simpa using e_int 0

theorem norm_e (θ : ℝ) : ‖e θ‖ = 1 := by
  unfold e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem e_eq_e {x y : ℝ} (h : e x = e y) : ∃ k : ℤ, x = y + k := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨n, ?_⟩
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have : ((x : ℝ) : ℂ) = ((y + n : ℝ) : ℂ) := by
    apply mul_left_cancel₀ h2
    rw [hn]
    push_cast
    ring
  exact_mod_cast this

/-- Every `y : ℂ` is `r · e θ` with `r ≥ 0`. -/
theorem polar (y : ℂ) : ∃ r : ℝ, 0 ≤ r ∧ ∃ θ : ℝ, y = r * e θ := by
  refine ⟨‖y‖, norm_nonneg _, y.arg / (2 * Real.pi), ?_⟩
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  unfold e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((y.arg / (2 * Real.pi) : ℝ) : ℂ) =
      (y.arg : ℂ) * Complex.I by push_cast; field_simp]
  exact (Complex.norm_mul_exp_arg_mul_I y).symm

/-- D6.4: the closed sector `X_f = { r · exp(2πiθ) : r ≥ 0, 0 ≤ θ ≤ a }`. -/
def sector (a : ℝ) : Set ℂ :=
  {z | ∃ r : ℝ, 0 ≤ r ∧ ∃ θ ∈ Icc (0 : ℝ) a, z = r * e θ}

theorem mem_sector_of {a r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc (0 : ℝ) a) (k : ℤ) :
    (r : ℂ) * e (θ + k) ∈ sector a :=
  ⟨r, hr, θ, hθ, by rw [e_add, e_int, mul_one]⟩

theorem mem_sector_unit {a ψ : ℝ} (h : e ψ ∈ sector a) : ∃ k : ℤ, ψ - k ∈ Icc (0 : ℝ) a := by
  obtain ⟨r, hr, θ, hθ, heq⟩ := h
  have hn := congrArg norm heq
  rw [norm_mul, norm_e, norm_e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr,
    mul_one] at hn
  rw [← hn, Complex.ofReal_one, one_mul] at heq
  obtain ⟨k, hk⟩ := e_eq_e heq
  exact ⟨k, by rw [hk, add_sub_cancel_right]; exact hθ⟩

/-! ### The system ROT(ε, a, cost) -/

/-- D6.4: the two costs, (i) `c ≡ 0` and (ii) `c(z,u) = ∫ u²`. -/
inductive Cost
  /-- cost (i): `c ≡ 0` -/
  | zero
  /-- cost (ii): `c(z,u) = ∫ u²` -/
  | sq

/-- D6.4: the running cost. -/
noncomputable def cost : Cost → Signal ε → ℝ
  | .zero, _ => 0
  | .sq, s => ∫ τ, s.u τ ^ 2

/-- D6.4: the flow `φ(z,u) = exp(2πi(t + ∫u)) · z` with `t = dur u`. -/
noncomputable def flow (z : ℂ) (s : Signal ε) : ℂ :=
  e ((s.dur : ℝ) + ∫ τ, s.u τ) * z

/-- D6.4: the system ROT(ε, a, cost): `X = ℂ`, `adm ≡ True`, `X_f` the sector, `V_f ≡ 0`. -/
noncomputable def system (ε a : ℝ) (hε : 0 < ε) (c : Cost) : CTSystem ℂ (Signal ε) where
  dur := Signal.dur
  nil := nil hε.le
  app := app
  dur_nil := rfl
  dur_app _ _ := rfl
  eq_nil s h := Signal.ext' h (funext fun τ => s.supp τ (by simp [h]))
  split w s t h := by
    refine ⟨(left w s, right w s t h), ⟨rfl, rfl, ?_⟩, ?_⟩
    · refine Signal.ext' h.symm (funext fun τ => ?_)
      show (if τ < s then (if τ < s then w.u τ else 0)
        else (if 0 ≤ τ - s then w.u (τ - s + s) else 0)) = w.u τ
      split_ifs with h1 h2
      · rfl
      · rw [sub_add_cancel]
      · exact absurd (sub_nonneg.2 (not_lt.1 h1)) h2
    · rintro ⟨q1, q2⟩ ⟨hq1, hq2, hq⟩
      have hw : ∀ τ, w.u τ = (app q1 q2).u τ := fun τ => by rw [hq]
      refine Prod.ext (Signal.ext' hq1 (funext fun τ => ?_))
        (Signal.ext' hq2 (funext fun τ => ?_))
      · show q1.u τ = if τ < s then w.u τ else 0
        split_ifs with h1
        · rw [hw, app_u, q2.supp (τ - q1.dur) fun hm => by rw [hq1] at hm; linarith [hm.1],
            add_zero]
        · exact q1.supp τ fun hm => h1 (by rw [← hq1]; exact hm.2)
      · show q2.u τ = if 0 ≤ τ then w.u (τ + s) else 0
        split_ifs with h1
        · rw [hw, app_u, q1.supp (τ + s) fun hm => by rw [hq1] at hm; linarith [hm.2],
            zero_add, hq1, add_sub_cancel_right]
        · exact q2.supp τ fun hm => h1 hm.1
  φ := flow
  φ_nil z := by simp [flow, nil, e_zero]
  φ_app z s t := by
    show e (((s.dur + t.dur : ℝ≥0) : ℝ) + ∫ τ, (app s t).u τ) * z =
      e ((t.dur : ℝ) + ∫ τ, t.u τ) * (e ((s.dur : ℝ) + ∫ τ, s.u τ) * z)
    rw [← mul_assoc, ← e_add, integral_app, NNReal.coe_add]
    congr 1
    exact congrArg e (by ring)
  adm _ _ := True
  adm_nil _ := trivial
  adm_app _ _ _ := ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  c _ s := cost c s
  c_nil _ := by
    cases c
    · rfl
    · simp [cost, nil]
  c_app _ s t := by
    cases c
    · simp [cost]
    · show ∫ τ, (app s t).u τ ^ 2 = (∫ τ, s.u τ ^ 2) + ∫ τ, t.u τ ^ 2
      exact integral_sq_app s t
  Vf _ := 0
  Xf := sector a

/-- D6.4: `T_c = (1 − a)/(2ε)`. -/
noncomputable def Tc (ε a : ℝ) : ℝ :=
  (1 - a) / (2 * ε)

/-- D6.4: `D_ε = ⋃_{m ≥ 1} [m/(1+ε), m/(1−ε)]`. -/
noncomputable def D (ε : ℝ) : Set ℝ :=
  ⋃ (m : ℕ) (_ : 1 ≤ m), Icc ((m : ℝ) / (1 + ε)) ((m : ℝ) / (1 - ε))

/-! ### Basic facts -/

variable {a : ℝ}

theorem J_eq (hε : 0 < ε) (c : Cost) (z : ℂ) (s : Signal ε) :
    (system ε a hε c).J z s = cost c s := by
  show cost c s + 0 = cost c s
  rw [add_zero]

theorem flow_e (z : ℂ) (s : Signal ε) (r θ : ℝ) (hz : z = r * e θ) :
    flow z s = r * e (θ + s.dur + ∫ τ, s.u τ) := by
  rw [flow, hz, show θ + (s.dur : ℝ) + ∫ τ, s.u τ = ((s.dur : ℝ) + ∫ τ, s.u τ) + θ by ring, e_add ((s.dur : ℝ) + ∫ τ, s.u τ) θ]
  ring

/-- For `|σ| ≤ εd` there is a signal of duration `d` with `∫u = σ`. -/
theorem exists_signal (hε : 0 < ε) (d : ℝ≥0) (σ : ℝ) (hσ : |σ| ≤ ε * d) :
    ∃ s : Signal ε, s.dur = d ∧ ∫ τ, s.u τ = σ := by
  rcases eq_or_lt_of_le (NNReal.coe_nonneg d) with hd | hd
  · have hd' : (d : ℝ) = 0 := hd.symm
    rw [hd', mul_zero] at hσ
    have hσ0 : σ = 0 := abs_nonpos_iff.1 hσ
    refine ⟨const d 0 (by simpa using hε.le), rfl, ?_⟩
    rw [integral_const, hσ0, mul_zero]
  · have hc : |σ / d| ≤ ε := by
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
      exact hσ
    refine ⟨const d (σ / d) hc, rfl, ?_⟩
    rw [integral_const]
    field_simp

/-- The zero signal of duration `d`: `φ` rotates by `d` turns and the cost is `0`. -/
theorem exists_zero_signal (hε : 0 < ε) (c : Cost) (d : ℝ≥0) :
    ∃ s : Signal ε, s.dur = d ∧ ∫ τ, s.u τ = 0 ∧ cost c s = 0 := by
  refine ⟨const d 0 (by simpa using hε.le), rfl, by rw [integral_const, mul_zero], ?_⟩
  cases c
  · rfl
  · show ∫ τ, (Ico (0 : ℝ) d).indicator (fun _ => (0 : ℝ)) τ ^ 2 = 0
    simp

theorem reach_univ (hε : 0 < ε) (c : Cost) (δ : ℝ≥0) (y : ℂ) :
    y ∈ (system ε a hε c).reach δ := by
  obtain ⟨s, hs, hint, -⟩ := exists_zero_signal hε c δ
  refine ⟨e (-(δ : ℝ)) * y, s, hs, trivial, ?_⟩
  show flow _ s = y
  rw [flow, hs, hint, add_zero, ← mul_assoc, ← e_add, add_neg_cancel, e_zero, one_mul]

theorem mem_D_iff {δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    δ ∈ D ε ↔ ∃ m : ℕ, 1 ≤ m ∧ δ * (1 - ε) ≤ m ∧ (m : ℝ) ≤ δ * (1 + ε) := by
  simp only [D, mem_iUnion, mem_Icc, exists_prop]
  refine exists_congr fun m => and_congr_right fun _ => ?_
  rw [div_le_iff₀ (by linarith), le_div_iff₀ (by linarith)]
  exact and_comm

/-! ### Theorem 6.4 -/

/-- Theorem 6.4(a): for ROT(ε, a, ·) with either cost, `SH(T,m)` for every integer `m ≥ 1` and
every `T ≥ m`. -/
theorem sh_nat (ε a : ℝ) (hε : 0 < ε) (_hε1 : ε < 1) (_ha : 0 < a) (_ha1 : a < 1) (c : Cost)
    (m : ℕ) (hm : 1 ≤ m) (T : ℝ≥0) (hT : (m : ℝ≥0) ≤ T) : (system ε a hε c).SH T m := by
  have hm0 : (0 : ℝ≥0) < m := by exact_mod_cast hm
  refine (CT.sh_iff _ T m hm0 hT).1.2 fun y _ =>
    CTSystem.value_le_value_of _ fun u'' hu'' => ?_
  obtain ⟨s, hs, hint, hcost⟩ := exists_zero_signal hε c (m : ℝ≥0)
  have hflow : (system ε a hε c).φ y s = y := by
    show flow y s = y
    rw [flow, hs, hint, add_zero, show ((m : ℝ≥0) : ℝ) = ((m : ℤ) : ℝ) by simp, e_int, one_mul]
  have hv := (system ε a hε c).app_mem_admSet (v := u'') hs trivial (by rw [hflow]; exact hu'')
  rw [add_tsub_cancel_of_le hT] at hv
  refine ⟨_, hv, le_of_eq ?_⟩
  rw [CTSystem.J_app, hflow]
  show cost c s + _ = _
  rw [hcost, zero_add]

/-- Theorem 6.4(b): for ROT(ε, a, ·) with either cost, `¬SH(T,δ)` whenever `0 < δ ≤ T < T_c`
and `δ ∉ D_ε`; in particular `¬SH(T,1/2)` for every `T ∈ [1/2, T_c)`. -/
theorem not_sh (ε a : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (ha : 0 < a) (_ha1 : a < 1) (c : Cost) :
    (∀ T δ : ℝ≥0, 0 < δ → δ ≤ T → (T : ℝ) < Tc ε a → (δ : ℝ) ∉ D ε →
        ¬ (system ε a hε c).SH T δ) ∧
      ∀ T : ℝ≥0, 1 / 2 ≤ T → (T : ℝ) < Tc ε a → ¬ (system ε a hε c).SH T (1 / 2) := by
  have main : ∀ T δ : ℝ≥0, 0 < δ → δ ≤ T → (T : ℝ) < Tc ε a → (δ : ℝ) ∉ D ε →
      ¬ (system ε a hε c).SH T δ := by
    intro T δ hδ hδT hT hD hSH
    have hSH' := (CT.sh_iff _ T δ hδ hδT).1.1 hSH
    set t : ℝ := (T : ℝ) with ht
    set d : ℝ := (δ : ℝ) with hd
    have hd0 : 0 < d := hδ
    have hdt : d ≤ t := hδT
    have hTd : ((T - δ : ℝ≥0) : ℝ) = t - d := NNReal.coe_sub hδT
    have hT2 : t * (2 * ε) < 1 - a := (lt_div_iff₀ (by positivity)).1 hT
    have hεtd : 0 ≤ ε * (t - d) := mul_nonneg hε.le (by linarith)
    have hεt : 0 ≤ ε * t := mul_nonneg hε.le (by linarith)
    -- the integer `n` below `δ(1−ε)` with `δ(1+ε) < n + 1`
    set n : ℤ := ⌊d * (1 + ε)⌋ with hn
    have hn1 : (n : ℝ) ≤ d * (1 + ε) := Int.floor_le _
    have hn2 : d * (1 + ε) < n + 1 := Int.lt_floor_add_one _
    have hn3 : (n : ℝ) < d * (1 - ε) := by
      by_contra hcon
      have hge : d * (1 - ε) ≤ n := not_lt.1 hcon
      have hpos : (0 : ℝ) < n := lt_of_lt_of_le (mul_pos hd0 (by linarith)) hge
      have hn0 : 0 ≤ n := by exact_mod_cast hpos.le
      refine hD ((mem_D_iff hε hε1).2 ⟨n.toNat, ?_, ?_, ?_⟩)
      · have : (0 : ℤ) < n := by exact_mod_cast hpos
        omega
      · rw [show ((n.toNat : ℕ) : ℝ) = n by exact_mod_cast Int.toNat_of_nonneg hn0]
        exact hge
      · rw [show ((n.toNat : ℕ) : ℝ) = n by exact_mod_cast Int.toNat_of_nonneg hn0]
        exact hn1
    -- the starting angle `θ₀`
    set ℓ := max ((n : ℝ) + a - t * (1 - ε)) (-((t - d) * (1 + ε))) with hℓ
    set r := min ((n : ℝ) + 1 - t * (1 + ε)) (a - (t - d) * (1 - ε)) with hr
    have hℓr : ℓ < r := max_lt (lt_min (by linarith) (by linarith))
      (lt_min (by linarith) (by linarith))
    set θ₀ := (ℓ + r) / 2 with hθ₀
    have hθ1 : (n : ℝ) + a - t * (1 - ε) < θ₀ := (le_max_left _ _).trans_lt (by linarith)
    have hθ2 : -((t - d) * (1 + ε)) < θ₀ := (le_max_right _ _).trans_lt (by linarith)
    have hθ3 : θ₀ < (n : ℝ) + 1 - t * (1 + ε) := (by linarith : θ₀ < r).trans_le (min_le_left _ _)
    have hθ4 : θ₀ < a - (t - d) * (1 - ε) := (by linarith : θ₀ < r).trans_le (min_le_right _ _)
    -- `A_{T−δ}(e θ₀) ≠ ∅`
    set σ := max (-θ₀ - (t - d)) (-(ε * (t - d))) with hσ
    have hσabs : |σ| ≤ ε * ((T - δ : ℝ≥0) : ℝ) := by
      rw [hTd]
      refine abs_le.2 ⟨by linarith [le_max_right (-θ₀ - (t - d)) (-(ε * (t - d)))], ?_⟩
      exact max_le (by linarith) (by linarith)
    obtain ⟨u'', hdur, hint⟩ := exists_signal hε (T - δ) σ hσabs
    have hψ0 : 0 ≤ θ₀ + (t - d) + σ := by linarith [le_max_left (-θ₀ - (t - d)) (-(ε * (t - d)))]
    have hψa : θ₀ + (t - d) + σ ≤ a := by
      have : σ ≤ a - θ₀ - (t - d) := max_le (by linarith) (by linarith)
      linarith
    have hu'' : u'' ∈ (system ε a hε c).admSet (T - δ) (e θ₀) := by
      refine ⟨hdur, trivial, ?_⟩
      show flow (e θ₀) u'' ∈ sector a
      rw [flow_e (e θ₀) u'' 1 θ₀ (by simp), hdur, hTd, hint]
      simpa using mem_sector_of zero_le_one ⟨hψ0, hψa⟩ 0
    have hfin : (system ε a hε c).value (T - δ) (e θ₀) < ⊤ :=
      lt_of_le_of_lt ((system ε a hε c).value_le_J hu'') (EReal.coe_lt_top _)
    -- `A_T(e θ₀) = ∅`
    have hempty : ∀ v, v ∉ (system ε a hε c).admSet T (e θ₀) := by
      rintro v ⟨hv1, -, hv2⟩
      have hv2' : flow (e θ₀) v ∈ sector a := hv2
      rw [flow_e (e θ₀) v 1 θ₀ (by simp), Complex.ofReal_one, one_mul] at hv2'
      obtain ⟨k, hk1, hk2⟩ := mem_sector_unit hv2'
      have hb := abs_le.1 v.abs_integral_le
      have hvd : (v.dur : ℝ) = t := by rw [show v.dur = T from hv1]
      rw [hvd] at hb hk1 hk2
      have hk3 : (n : ℝ) < k := by linarith
      have hk4 : (k : ℝ) < n + 1 := by linarith
      have h3 : n < k := by exact_mod_cast hk3
      have h4 : k < n + 1 := by exact_mod_cast hk4
      omega
    have htop := (system ε a hε c).value_eq_top hempty
    have := hSH' (e θ₀) (reach_univ hε c δ (e θ₀))
    rw [htop] at this
    exact absurd (lt_of_le_of_lt this hfin) (lt_irrefl _)
  refine ⟨main, fun T hT hTc => main T (1 / 2) (by norm_num) hT hTc ?_⟩
  rw [mem_D_iff hε hε1]
  rintro ⟨m, hm, -, hm2⟩
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast at hm2
  linarith

/-- Theorem 6.4(c): with cost (i) and `0 < δ ≤ T`, `SH(T,δ) ⇔ (δ ∈ D_ε ∨ T ≥ T_c)`. -/
theorem sh_iff (ε a : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (ha : 0 < a) (ha1 : a < 1) (T δ : ℝ≥0)
    (hδ : 0 < δ) (hδT : δ ≤ T) :
    (system ε a hε .zero).SH T δ ↔ ((δ : ℝ) ∈ D ε ∨ Tc ε a ≤ T) := by
  constructor
  · intro h
    by_contra hn
    rw [not_or, not_le] at hn
    exact (not_sh ε a hε hε1 ha ha1 .zero).1 T δ hδ hδT hn.2 hn.1 h
  · intro hor
    refine (CT.sh_iff _ T δ hδ hδT).1.2 fun y _ =>
      CTSystem.value_le_value_of _ fun u'' hu'' => ?_
    have hJ : ∀ s, (system ε a hε .zero).J y s = 0 := fun s => J_eq hε .zero y s
    suffices hne : ∃ v, v ∈ (system ε a hε .zero).admSet T y by
      obtain ⟨v, hv⟩ := hne
      exact ⟨v, hv, by rw [hJ, hJ]⟩
    rcases hor with hD | hT
    · obtain ⟨m, -, hm1, hm2⟩ := (mem_D_iff hε hε1).1 hD
      have hσ : |(m : ℝ) - δ| ≤ ε * δ := abs_le.2 ⟨by linarith, by linarith⟩
      obtain ⟨u', hdur, hint⟩ := exists_signal hε δ _ hσ
      have hflow : (system ε a hε .zero).φ y u' = y := by
        show flow y u' = y
        rw [flow, hdur, hint, show (δ : ℝ) + ((m : ℝ) - δ) = ((m : ℤ) : ℝ) by push_cast; ring,
          e_int, one_mul]
      have hv := (system ε a hε .zero).app_mem_admSet (v := u'') hdur trivial
        (by rw [hflow]; exact hu'')
      rw [add_tsub_cancel_of_le hδT] at hv
      exact ⟨_, hv⟩
    · obtain ⟨r, hr, θ₀, hy⟩ := polar y
      set t : ℝ := (T : ℝ) with ht
      have hT2 : 1 - a ≤ t * (2 * ε) := (div_le_iff₀ (by positivity)).1 hT
      set k : ℤ := ⌊θ₀ + t + ε * t⌋ with hk
      have hk1 : (k : ℝ) ≤ θ₀ + t + ε * t := Int.floor_le _
      have hk2 : θ₀ + t + ε * t < k + 1 := Int.lt_floor_add_one _
      set fr := θ₀ + t + ε * t - k with hfr
      set σ := if fr ≤ a then ε * t else ε * t - (fr - a) with hσ
      have hεt : 0 ≤ ε * t := mul_nonneg hε.le (by positivity)
      have hσabs : |σ| ≤ ε * t := by
        rw [hσ]
        split_ifs with h
        · rw [abs_of_nonneg hεt]
        · exact abs_le.2 ⟨by linarith, by linarith⟩
      obtain ⟨v, hdur, hint⟩ := exists_signal hε T σ hσabs
      have hψ : θ₀ + t + σ - k ∈ Icc (0 : ℝ) a := by
        rw [hσ]
        split_ifs with h
        · exact ⟨by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith⟩
      refine ⟨v, hdur, trivial, ?_⟩
      show flow y v ∈ sector a
      rw [flow_e y v r θ₀ hy, hdur, hint]
      have := mem_sector_of hr hψ k
      rwa [sub_add_cancel] at this

end Rot

end MPC
