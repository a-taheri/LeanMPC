module

public import LeanMPCTheorems.Basic.Properties
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Finite.Lemmas

/-!
# Horizon conditions, profiles, onsets, Lemma 1

A rung is a horizon condition `Λ(a,b)` (Definition 2), and the true rungs form `𝒯(P)`.

* Definition 2: `MPC.Problem.Rung` (Λ), `MPC.Omega` (Ω), `MPC.Problem.trueRungs` (𝒯), `MPC.IsUpSet`,
  `MPC.principalUpSet` (↑p).
* Profiles (Section 3): `MPC.Problem.profile` (β(P)), `MPC.IsAdmissibleProfile`,
  `MPC.ofProfile` (U_β), `MPC.profileOf` (β^U), `MPC.rhoOf` (the notation ρ = β − 1).
* Onsets (Section 3): `MPC.Problem.onsetS` (N_S), `MPC.Problem.onsetT` (N_T).
* Lemma 1: `MPC.rung_succ_right`, `MPC.rung_shift`, `MPC.trueRungs_isUpSet`,
  `MPC.rung_iff_shiftProp`, `MPC.rung_zero_iff_wtc`, `MPC.rung_diag_iff`,
  `MPC.wtc_of_terminalLaw`, `MPC.terminalLaw_of_wtc_of_attained`,
  `MPC.terminalLaw_of_wtc_of_finite`.

The converse in Lemma 1(c) assumes `Nonempty (X → U)`. Without it
the converse is false when `X` is nonempty and `U` is empty: then there is no map `κ_f : X → U` at
all, while the other hypotheses hold vacuously (`MPC.terminalLaw_of_wtc_of_attained_needs_maps`).
-/

@[expose] public section

namespace MPC

/-! ### Helpers on `EReal` and attained infima -/

/-- In `EReal`: if `V ≤ c + δ` for every `δ > 0` (`c` real), then `V ≤ c`. -/
theorem ereal_le_of_forall_pos_le_add {V : EReal} {c : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → V ≤ ((c + δ : ℝ) : EReal)) : V ≤ c := by
  induction V with
  | bot => exact bot_le
  | top => exact absurd (h 1 one_pos) (not_le.2 (EReal.coe_lt_top _))
  | coe v =>
    exact EReal.coe_le_coe_iff.2
      (le_of_forall_pos_le_add fun δ hδ => EReal.coe_le_coe_iff.1 (h δ hδ))

/-- A real summand on the left can be cancelled in `EReal`. -/
theorem ereal_coe_add_le_coe_add_iff (c : ℝ) {y z : EReal} :
    (c : EReal) + y ≤ (c : EReal) + z ↔ y ≤ z := by
  have cancel : ∀ w : EReal, ((-c : ℝ) : EReal) + ((c : EReal) + w) = w := fun w => by
    rw [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add]
  refine ⟨fun h => ?_, fun h => add_le_add le_rfl h⟩
  have h' := add_le_add (le_refl ((-c : ℝ) : EReal)) h
  rwa [cancel, cancel] at h'

/-- If an infimum over a set is `< r`, then some member is `< r`. -/
theorem exists_lt_of_biInf_lt {ι : Type*} {s : Set ι} {g : ι → EReal} {r : EReal}
    (h : ⨅ i ∈ s, g i < r) : ∃ i ∈ s, g i < r := by
  obtain ⟨i, hi⟩ := iInf_lt_iff.1 h
  obtain ⟨his, hlt⟩ := iInf_lt_iff.1 hi
  exact ⟨i, his, hlt⟩

/-- `⨅_{i ∈ s} g(i) ≤ C` in `EReal` iff for every `δ > 0` some `i ∈ s` has `g(i) ≤ C + δ`. -/
theorem biInf_le_coe_iff {ι : Type*} (s : Set ι) (g : ι → ℝ) (C : ℝ) :
    ⨅ i ∈ s, (g i : EReal) ≤ C ↔ ∀ δ : ℝ, 0 < δ → ∃ i ∈ s, g i ≤ C + δ := by
  constructor
  · intro h δ hδ
    have hlt : ⨅ i ∈ s, (g i : EReal) < ((C + δ : ℝ) : EReal) :=
      h.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
    obtain ⟨i, his, hi⟩ := exists_lt_of_biInf_lt hlt
    exact ⟨i, his, (EReal.coe_lt_coe_iff.1 hi).le⟩
  · intro h
    refine ereal_le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨i, his, hi⟩ := h δ hδ
    exact (iInf₂_le i his).trans (EReal.coe_le_coe_iff.2 hi)

/-- The infimum (taken in `EReal`) of a set `A ⊆ ℝ` is *attained* if it belongs to `A`
(as in Lemma 1(c)). -/
def InfAttained (A : Set ℝ) : Prop :=
  ∃ c ∈ A, (c : EReal) = ⨅ c' ∈ A, (c' : EReal)

/-- An attained infimum is a minimum, and conversely. -/
theorem infAttained_iff (A : Set ℝ) : InfAttained A ↔ ∃ c ∈ A, ∀ c' ∈ A, c ≤ c' := by
  constructor
  · rintro ⟨c, hc, heq⟩
    refine ⟨c, hc, fun c' hc' => EReal.coe_le_coe_iff.1 ?_⟩
    rw [heq]
    exact iInf₂_le c' hc'
  · rintro ⟨c, hc, hmin⟩
    exact ⟨c, hc, le_antisymm (le_iInf₂ fun c' hc' => EReal.coe_le_coe_iff.2 (hmin c' hc'))
      (iInf₂_le c hc)⟩

/-- The infimum of a finite nonempty set of reals is attained. -/
theorem infAttained_of_finite {A : Set ℝ} (hA : A.Finite) (hne : A.Nonempty) :
    InfAttained A := by
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image A id hA hne
  exact (infAttained_iff A).2 ⟨c, hc, hmin⟩

/-! ### Horizon conditions, Ω, up-sets (Definition 2) -/

/-- `Ω = { (a,N) ∈ ℕ × ℕ : a ≤ N }`, with the componentwise order (the product order of
`ℕ × ℕ`). -/
def Omega : Set (ℕ × ℕ) :=
  {p | p.1 ≤ p.2}

/-- Up-set: `S ⊆ Ω` is an up-set if `p ∈ S`, `q ∈ Ω` and `p ≤ q` imply `q ∈ S`. -/
def IsUpSet (S : Set (ℕ × ℕ)) : Prop :=
  S ⊆ Omega ∧ ∀ p ∈ S, ∀ q ∈ Omega, p ≤ q → q ∈ S

/-- The principal up-set `↑p = { q ∈ Ω : p ≤ q }`. -/
def principalUpSet (p : ℕ × ℕ) : Set (ℕ × ℕ) :=
  {q | q ∈ Omega ∧ p ≤ q}

theorem principalUpSet_isUpSet (p : ℕ × ℕ) : IsUpSet (principalUpSet p) :=
  ⟨fun _ hq => hq.1, fun _ hq _ hr hqr => ⟨hr, le_trans hq.2 hqr⟩⟩

/-! ### Profiles -/

/-- `β : ℕ → ℕ∞` is admissible if `β_a ≠ ∞ ⇒ β_{a+1} ≤ β_a − 1` for every `a`
(truncated subtraction in `ℕ∞`, so `0 − 1 = 0`). -/
def IsAdmissibleProfile (β : ℕ → ℕ∞) : Prop :=
  ∀ a, β a ≠ ⊤ → β (a + 1) ≤ β a - 1

/-- `U_β = { (a,N) ∈ Ω : β_a ≤ N − a }`. -/
def ofProfile (β : ℕ → ℕ∞) : Set (ℕ × ℕ) :=
  {p | p ∈ Omega ∧ β p.1 ≤ ((p.2 - p.1 : ℕ) : ℕ∞)}

/-- `β^S_a = min { N − a : (a,N) ∈ S } ∈ ℕ∞` (the minimum of the empty set is `∞`). -/
noncomputable def profileOf (S : Set (ℕ × ℕ)) (a : ℕ) : ℕ∞ :=
  ⨅ (N : ℕ) (_ : (a, N) ∈ S), ((N - a : ℕ) : ℕ∞)

/-- Equivalent notation: `ρ_a = β_a − 1 ∈ {−1,0,1,…} ∪ {∞}`, as an element of
`WithTop ℤ` (`∞ − 1 = ∞`). -/
def rhoOf (β : ℕ → ℕ∞) (a : ℕ) : WithTop ℤ :=
  ENat.map (fun n : ℕ => (n : ℤ) - 1) (β a)

/-- `ρ_a = −1` exactly when `β_a = 0`. -/
theorem rhoOf_eq_neg_one_iff (β : ℕ → ℕ∞) (a : ℕ) :
    rhoOf β a = ((-1 : ℤ) : WithTop ℤ) ↔ β a = 0 := by
  unfold rhoOf
  generalize β a = e
  induction e using ENat.recTopCoe with
  | top =>
    simp only [ENat.map_top, ENat.top_ne_zero, iff_false]
    exact WithTop.top_ne_coe
  | coe n =>
    simp only [ENat.map_natCast, WithTop.coe_inj, Nat.cast_eq_zero]
    omega

/-- `β = ρ + 1`, so the notation `ρ` carries the same information as the profile `β`. -/
theorem rhoOf_add_one (β : ℕ → ℕ∞) (a : ℕ) :
    rhoOf β a + 1 = ENat.map (fun n : ℕ => (n : ℤ)) (β a) := by
  unfold rhoOf
  generalize β a = e
  induction e using ENat.recTopCoe with
  | top => simp
  | coe n =>
    simp only [ENat.map_natCast]
    rw [← WithTop.coe_one, ← WithTop.coe_add, sub_add_cancel]

/-- The passage `β ↦ ρ` loses no information. -/
theorem rhoOf_injective : Function.Injective rhoOf := by
  intro β β' h
  funext a
  have h1 := rhoOf_add_one β a
  rw [congrFun h a, rhoOf_add_one β' a] at h1
  generalize β a = e at h1
  generalize β' a = e' at h1
  induction e using ENat.recTopCoe with
  | top =>
    induction e' using ENat.recTopCoe with
    | top => rfl
    | coe n => simp at h1
  | coe m =>
    induction e' using ENat.recTopCoe with
    | top => simp at h1
    | coe n =>
      simp only [ENat.map_natCast, WithTop.coe_inj, Nat.cast_inj] at h1
      rw [h1]

namespace Problem

variable {X U : Type*} (P : Problem X U)

/-- Horizon condition (Definition 2): `Λ(a,b) :⇔ ∀ s ∈ R_b, V_{a+1}(s) ≤ V_a(s)`. -/
def Rung (a b : ℕ) : Prop :=
  ∀ s ∈ P.reach b, P.value (a + 1) s ≤ P.value a s

/-- The set of true rungs (Definition 2): `𝒯(P) = { (a,N) ∈ Ω : Λ(a, N − a) }`. -/
def trueRungs : Set (ℕ × ℕ) :=
  {p | p ∈ Omega ∧ P.Rung p.1 (p.2 - p.1)}

/-- Profile: `β_a(P) = min { b ∈ ℕ : Λ(a,b) } ∈ ℕ∞`. -/
noncomputable def profile (a : ℕ) : ℕ∞ :=
  ⨅ (b : ℕ) (_ : P.Rung a b), (b : ℕ∞)

/-- Onset of the shift property: `N_S = min { N ≥ 1 : S_N } ∈ ℕ∞`
(`N ≥ 1` is the instance `NeZero N`, as for `S_N`). -/
noncomputable def onsetS : ℕ∞ :=
  ⨅ (N : ℕ) (_ : NeZero N) (_ : P.ShiftProp N), (N : ℕ∞)

/-- Onset of the weak terminal condition: `N_T = min { N ≥ 1 : WTC_N } ∈ ℕ∞`. -/
noncomputable def onsetT : ℕ∞ :=
  ⨅ (N : ℕ) (_ : 1 ≤ N) (_ : P.WTC N), (N : ℕ∞)

/-! ### API for the horizon conditions -/

theorem mem_trueRungs {p : ℕ × ℕ} : p ∈ P.trueRungs ↔ p.1 ≤ p.2 ∧ P.Rung p.1 (p.2 - p.1) :=
  Iff.rfl

theorem reach_antitone {b b' : ℕ} (h : b ≤ b') : P.reach b' ⊆ P.reach b := by
  induction b', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (P.reach_succ_subset n).trans ih

theorem finalState_mem_reach {b : ℕ} {x : X} {p : Fin b → U} (hp : P.Pre b x p) :
    P.finalState b x p ∈ P.reach b :=
  (P.mem_reach_iff b _).2 ⟨x, p, hp, rfl⟩

theorem cost_succ (N : ℕ) (x : X) (u : Fin (N + 1) → U) :
    P.cost (N + 1) x u = P.ℓ x (u 0) + P.cost N (P.f x (u 0)) (Fin.tail u) :=
  rfl

theorem cost_cons (N : ℕ) (x : X) (a : U) (w : Fin N → U) :
    P.cost (N + 1) x (Fin.cons a w) = P.ℓ x a + P.cost N (P.f x a) w := by
  rw [cost_succ, Fin.cons_zero, Fin.tail_cons]

theorem cons_mem_admSet_iff {N : ℕ} {x : X} {a : U} {w : Fin N → U} :
    (Fin.cons a w : Fin (N + 1) → U) ∈ P.admSet (N + 1) x ↔
      (x, a) ∈ P.Z ∧ w ∈ P.admSet N (P.f x a) := by
  rw [mem_admSet, Adm, Fin.cons_zero, Fin.tail_cons]
  rfl

/-- The first input of an admissible plan is admissible at the initial state. -/
theorem fst_mem_Z_of_mem_admSet {N : ℕ} [NeZero N] {x : X} {u : Fin N → U}
    (hu : u ∈ P.admSet N x) : (x, u 0) ∈ P.Z := by
  simpa using ((P.adm_iff_explicit N x u).1 hu).1 0

theorem value_zero_of_mem {x : X} (hx : x ∈ P.Xf) : P.value 0 x = P.Vf x :=
  le_antisymm (P.value_le_cost (u := Fin.elim0) hx) (P.le_value_iff.2 fun _ _ => le_rfl)

theorem value_zero_of_notMem {x : X} (hx : x ∉ P.Xf) : P.value 0 x = ⊤ := by
  rw [value_eq_top_iff, mem_feasible_iff]
  rintro ⟨u, hu⟩
  exact hx hu

theorem exists_cost_lt_of_value_lt {N : ℕ} {x : X} {r : EReal} (h : P.value N x < r) :
    ∃ u ∈ P.admSet N x, (P.cost N x u : EReal) < r :=
  exists_lt_of_biInf_lt h

theorem cost_nonneg (hℓ : ∀ y v, 0 ≤ P.ℓ y v) (hVf : ∀ y, 0 ≤ P.Vf y) (N : ℕ) (x : X)
    (u : Fin N → U) : 0 ≤ P.cost N x u := by
  induction N generalizing x with
  | zero => exact hVf x
  | succ N ih =>
    rw [cost_succ]
    exact add_nonneg (hℓ _ _) (ih _ _)

theorem pre_succ_iff {k : ℕ} (x : X) (p : Fin (k + 1) → U) :
    P.Pre (k + 1) x p ↔ (x, p 0) ∈ P.Z ∧ P.Pre k (P.f x (p 0)) (Fin.tail p) := by
  simp only [Pre, Fin.forall_fin_succ, Fin.val_zero, prefixState_zero, Fin.val_succ,
    P.prefixState_succ_eq_tail, Fin.tail]

theorem prefixCost_succ {k : ℕ} (x : X) (p : Fin (k + 1) → U) :
    P.prefixCost (k + 1) x p = P.ℓ x (p 0) + P.prefixCost k (P.f x (p 0)) (Fin.tail p) := by
  simp only [prefixCost, Fin.sum_univ_succ, Fin.val_zero, prefixState_zero, Fin.val_succ,
    P.prefixState_succ_eq_tail, Fin.tail]

end Problem

/-! ### Lemma 1 -/

section Lemma11

variable {X U : Type*} (P : Problem X U)

/-- Lemma 1(a): `Λ(a,b) ⇒ Λ(a,b+1)`. -/
theorem rung_succ_right {a b : ℕ} (h : P.Rung a b) : P.Rung a (b + 1) :=
  fun s hs => h s (P.reach_succ_subset b hs)

/-- Lemma 1(a): `Λ(a,b+1) ⇒ Λ(a+1,b)`. -/
theorem rung_shift {a b : ℕ} (h : P.Rung a (b + 1)) : P.Rung (a + 1) b := by
  intro s hs
  rw [P.value_succ (a + 1) s, P.value_succ a s]
  exact iInf₂_mono fun u hu => add_le_add le_rfl (h _ ⟨s, hs, u, hu, rfl⟩)

theorem rung_mono_right {a b b' : ℕ} (h : P.Rung a b) (hb : b ≤ b') : P.Rung a b' :=
  fun s hs => h s (P.reach_antitone hb hs)

/-- Iterating Lemma 1(a): `Λ(a, b + k) ⇒ Λ(a + k, b)`. -/
theorem rung_shift_iter {a b : ℕ} (k : ℕ) (h : P.Rung a (b + k)) : P.Rung (a + k) b := by
  induction k generalizing a with
  | zero => simpa using h
  | succ k ih =>
    have h' : P.Rung (a + 1) (b + k) := rung_shift P (by rwa [← Nat.add_assoc] at h)
    have h'' := ih h'
    rwa [show a + 1 + k = a + (k + 1) by omega] at h''

/-- Lemma 1(a): `𝒯(P)` is an up-set. -/
theorem trueRungs_isUpSet : IsUpSet P.trueRungs := by
  refine ⟨fun p hp => hp.1, ?_⟩
  rintro ⟨a, N⟩ hp ⟨a', N'⟩ hq hle
  have hΛ : P.Rung a (N - a) := hp.2
  have ha'N' : a' ≤ N' := hq
  have haa' : a ≤ a' := hle.1
  have hNN' : N ≤ N' := hle.2
  refine ⟨hq, ?_⟩
  show P.Rung a' (N' - a')
  have h1 : P.Rung a ((N' - a') + (a' - a)) := rung_mono_right P hΛ (by omega)
  have h2 := rung_shift_iter P (a' - a) h1
  rwa [show a + (a' - a) = a' by omega] at h2

/-- `Λ(M,1) ⇔ S_{M+1}` (the core of Lemma 1(b), first part). -/
theorem rung_one_iff_shiftProp (M : ℕ) : P.Rung M 1 ↔ P.ShiftProp (M + 1) := by
  constructor
  · intro hΛ x u hu δ hδ
    have hu' : (x, u 0) ∈ P.Z ∧ Fin.tail u ∈ P.admSet M (P.f x (u 0)) := hu
    have hy : P.f x (u 0) ∈ P.reach 1 := ⟨x, Set.mem_univ x, u 0, hu'.1, rfl⟩
    have hlt : P.value (M + 1) (P.f x (u 0)) <
        ((P.cost M (P.f x (u 0)) (Fin.tail u) + δ : ℝ) : EReal) :=
      calc P.value (M + 1) (P.f x (u 0)) ≤ P.value M (P.f x (u 0)) := hΛ _ hy
        _ ≤ P.cost M (P.f x (u 0)) (Fin.tail u) := P.value_le_cost hu'.2
        _ < ((P.cost M (P.f x (u 0)) (Fin.tail u) + δ : ℝ) : EReal) :=
          EReal.coe_lt_coe_iff.2 (by linarith)
    obtain ⟨v, hv, hvlt⟩ := P.exists_cost_lt_of_value_lt hlt
    refine ⟨v, hv, ?_⟩
    rw [P.cost_succ M x u]
    have := EReal.coe_lt_coe_iff.1 hvlt
    linarith
  · intro hS s hs
    obtain ⟨x, -, a, ha, rfl⟩ := hs
    refine P.le_value_iff.2 fun w hw => ereal_le_of_forall_pos_le_add fun δ hδ => ?_
    have hmem : (Fin.cons a w : Fin (M + 1) → U) ∈ P.admSet (M + 1) x :=
      P.cons_mem_admSet_iff.2 ⟨ha, hw⟩
    obtain ⟨v, hv, hvle⟩ := hS x _ hmem δ hδ
    rw [Fin.cons_zero] at hv hvle
    rw [P.cost_cons] at hvle
    calc P.value (M + 1) (P.f x a) ≤ P.cost (M + 1) (P.f x a) v := P.value_le_cost hv
      _ ≤ ((P.cost M (P.f x a) w + δ : ℝ) : EReal) := EReal.coe_le_coe_iff.2 (by linarith)

/-- Lemma 1(b), first part: for `N ≥ 1`, `(N−1,N) ∈ 𝒯 ⇔ S_N`. -/
theorem rung_iff_shiftProp (N : ℕ) [NeZero N] : (N - 1, N) ∈ P.trueRungs ↔ P.ShiftProp N := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
  rw [P.mem_trueRungs]
  show M + 1 - 1 ≤ M + 1 ∧ P.Rung (M + 1 - 1) (M + 1 - (M + 1 - 1)) ↔ P.ShiftProp (M + 1)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  exact ⟨fun h => (rung_one_iff_shiftProp P M).1 h.2,
    fun h => ⟨by omega, (rung_one_iff_shiftProp P M).2 h⟩⟩

/-- `Λ(0,N) ⇔ WTC_N` (the core of Lemma 1(b), second part). -/
theorem rung_zero_iff_wtc' (N : ℕ) : P.Rung 0 N ↔ P.WTC N := by
  constructor
  · intro hΛ y hy δ hδ
    have hlt : P.value 1 y < ((P.Vf y + δ : ℝ) : EReal) :=
      calc P.value (0 + 1) y ≤ P.value 0 y := hΛ y hy.2
        _ = P.Vf y := P.value_zero_of_mem hy.1
        _ < ((P.Vf y + δ : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
    obtain ⟨u, hu, hult⟩ := P.exists_cost_lt_of_value_lt hlt
    have hu' : (y, u 0) ∈ P.Z ∧ P.f y (u 0) ∈ P.Xf := hu
    refine ⟨u 0, hu'.1, hu'.2, ?_⟩
    have hc : P.cost 1 y u = P.ℓ y (u 0) + P.Vf (P.f y (u 0)) := rfl
    have := EReal.coe_lt_coe_iff.1 hult
    linarith
  · intro hW s hs
    by_cases hXf : s ∈ P.Xf
    · rw [P.value_zero_of_mem hXf]
      refine ereal_le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨v, hvZ, hvXf, hv⟩ := hW s ⟨hXf, hs⟩ δ hδ
      have hmem : (fun _ : Fin 1 => v) ∈ P.admSet 1 s := ⟨hvZ, hvXf⟩
      calc P.value (0 + 1) s ≤ P.cost 1 s (fun _ => v) := P.value_le_cost hmem
        _ = ((P.ℓ s v + P.Vf (P.f s v) : ℝ) : EReal) := rfl
        _ ≤ ((P.Vf s + δ : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hv
    · rw [P.value_zero_of_notMem hXf]
      exact le_top

/-- Lemma 1(b), second part: for `N ∈ ℕ`, `(0,N) ∈ 𝒯 ⇔ WTC_N`. -/
theorem rung_zero_iff_wtc (N : ℕ) : (0, N) ∈ P.trueRungs ↔ P.WTC N := by
  rw [P.mem_trueRungs]
  show 0 ≤ N ∧ P.Rung 0 (N - 0) ↔ P.WTC N
  rw [Nat.sub_zero]
  exact ⟨fun h => (rung_zero_iff_wtc' P N).1 h.2,
    fun h => ⟨Nat.zero_le N, (rung_zero_iff_wtc' P N).2 h⟩⟩

/-- Lemma 1(b), third part: for `N ∈ ℕ`, `(N,N) ∈ 𝒯 ⇔ ∀ x, V_{N+1}(x) ≤ V_N(x)`. -/
theorem rung_diag_iff (N : ℕ) :
    (N, N) ∈ P.trueRungs ↔ ∀ x, P.value (N + 1) x ≤ P.value N x := by
  rw [P.mem_trueRungs]
  show N ≤ N ∧ P.Rung N (N - N) ↔ _
  rw [Nat.sub_self]
  exact ⟨fun h x => h.2 x (Set.mem_univ x), fun h => ⟨le_rfl, fun x _ => h x⟩⟩

/-- Lemma 1(c), first part: if some `κ_f` satisfies (3)–(5) on `X_f ∩ R_N`, then `WTC_N`. -/
theorem wtc_of_terminalLaw (N : ℕ)
    (h : ∃ κf : X → U, P.TerminalLaw κf (P.Xf ∩ P.reach N)) : P.WTC N := by
  obtain ⟨κf, hκ⟩ := h
  intro y hy δ hδ
  obtain ⟨h4, h5, h6⟩ := hκ y hy
  exact ⟨κf y, h4, h5, by linarith⟩

/-- Lemma 1(c), converse: if `WTC_N` holds, some map `X → U` exists, and, for every
`y ∈ X_f ∩ R_N`, the infimum of `{ ℓ(y,v) + V_f(f(y,v)) : (y,v) ∈ Z, f(y,v) ∈ X_f }` is attained,
then some `κ_f` satisfies (3)–(5) on `X_f ∩ R_N`.

Without the hypothesis `Nonempty (X → U)` the statement
is false (`MPC.terminalLaw_of_wtc_of_attained_needs_maps`). -/
theorem terminalLaw_of_wtc_of_attained (N : ℕ) (hXU : Nonempty (X → U)) (hW : P.WTC N)
    (hatt : ∀ y ∈ P.Xf ∩ P.reach N,
      InfAttained {c | ∃ v, (y, v) ∈ P.Z ∧ P.f y v ∈ P.Xf ∧ P.ℓ y v + P.Vf (P.f y v) = c}) :
    ∃ κf : X → U, P.TerminalLaw κf (P.Xf ∩ P.reach N) := by
  classical
  obtain ⟨κ₀⟩ := hXU
  have key : ∀ y ∈ P.Xf ∩ P.reach N, ∃ v, (y, v) ∈ P.Z ∧ P.f y v ∈ P.Xf ∧
      P.ℓ y v + P.Vf (P.f y v) ≤ P.Vf y := by
    intro y hy
    obtain ⟨c, ⟨v, hvZ, hvXf, rfl⟩, hc⟩ := hatt y hy
    refine ⟨v, hvZ, hvXf, ?_⟩
    have hle : ⨅ c' ∈ {c | ∃ v, (y, v) ∈ P.Z ∧ P.f y v ∈ P.Xf ∧ P.ℓ y v + P.Vf (P.f y v) = c},
        (c' : EReal) ≤ P.Vf y := by
      refine ereal_le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨w, hwZ, hwXf, hw⟩ := hW y hy δ hδ
      exact (iInf₂_le _ ⟨w, hwZ, hwXf, rfl⟩).trans (EReal.coe_le_coe_iff.2 hw)
    rw [← hc] at hle
    exact EReal.coe_le_coe_iff.1 hle
  refine ⟨fun y => if h : y ∈ P.Xf ∩ P.reach N then Classical.choose (key y h) else κ₀ y,
    fun y hy => ?_⟩
  have hκ : (if h : y ∈ P.Xf ∩ P.reach N then Classical.choose (key y h) else κ₀ y) =
      Classical.choose (key y hy) := dite_eq_left hy
  rw [Problem.TerminalLawAt, hκ]
  exact Classical.choose_spec (key y hy)

/-- If `U` is finite and `WTC_N` holds, the infima in the converse of Lemma 1(c) are attained
(used for `terminalLaw_of_wtc_of_finite`). -/
theorem attained_of_wtc_of_finite [Finite U] (N : ℕ) (hW : P.WTC N) :
    ∀ y ∈ P.Xf ∩ P.reach N,
      InfAttained {c | ∃ v, (y, v) ∈ P.Z ∧ P.f y v ∈ P.Xf ∧ P.ℓ y v + P.Vf (P.f y v) = c} := by
  intro y hy
  refine infAttained_of_finite ((Set.finite_range fun v : U => P.ℓ y v + P.Vf (P.f y v)).subset ?_)
    ?_
  · rintro c ⟨v, -, -, rfl⟩
    exact ⟨v, rfl⟩
  · obtain ⟨v, hvZ, hvXf, -⟩ := hW y hy 1 one_pos
    exact ⟨_, v, hvZ, hvXf, rfl⟩

/-- Lemma 1(c), finite case: if `U` is finite and nonempty, then `WTC_N` implies that some `κ_f`
satisfies (3)–(5) on `X_f ∩ R_N`. -/
theorem terminalLaw_of_wtc_of_finite [Finite U] [Nonempty U] (N : ℕ) (hW : P.WTC N) :
    ∃ κf : X → U, P.TerminalLaw κf (P.Xf ∩ P.reach N) :=
  terminalLaw_of_wtc_of_attained P N ⟨fun _ => Classical.arbitrary U⟩ hW
    (attained_of_wtc_of_finite P N hW)

/-- The hypothesis `Nonempty (X → U)` of `terminalLaw_of_wtc_of_attained` cannot be dropped:
for `X = Unit`, `U = Empty`, `Z = ∅`, `X_f = ∅` and `N = 0`, `WTC_0` and the attainment
hypothesis hold vacuously, but there is no map `κ_f : X → U`. -/
theorem terminalLaw_of_wtc_of_attained_needs_maps :
    ∃ (P : Problem Unit Empty) (N : ℕ), P.WTC N ∧
      (∀ y ∈ P.Xf ∩ P.reach N,
        InfAttained {c | ∃ v, (y, v) ∈ P.Z ∧ P.f y v ∈ P.Xf ∧ P.ℓ y v + P.Vf (P.f y v) = c}) ∧
      ¬ ∃ κf : Unit → Empty, P.TerminalLaw κf (P.Xf ∩ P.reach N) := by
  refine ⟨⟨fun x _ => x, ∅, fun _ e => e.elim, fun _ => 0, ∅⟩, 0, ?_, ?_, ?_⟩
  · intro y hy
    simp at hy
  · intro y hy
    simp at hy
  · rintro ⟨κf, -⟩
    exact (κf ()).elim

end Lemma11

end MPC
