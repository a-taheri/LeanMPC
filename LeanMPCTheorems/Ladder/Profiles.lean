module

public import LeanMPCTheorems.Ladder.Rungs

/-!
# Theorem 1.1: the shape of the true-rung set

* 1.1(i): `MPC.profile_admissible`, `MPC.trueRungs_eq_ofProfile`;
* 1.1(ii): `MPC.ofProfile_profileOf`;
* 1.1(iii): `MPC.profileOf_ofProfile`.

Auxiliary: minima in `ℕ∞` written with `⨅` (`MPC.iInf_natCast_le_iff`,
`MPC.iInf_natCast_eq_top_iff`), `MPC.profile_le_iff` (`β_a ≤ b ⇔ Λ(a,b)`),
`MPC.profile_eq_profileOf_trueRungs` and `MPC.profileOf_principalUpSet`.
-/

@[expose] public section

namespace MPC

/-! ### Minima in `ℕ∞` -/

/-- A minimum `⨅_{N : p N} f(N)` in `ℕ∞` is `≤ n` iff some `N` with `p N` has `f(N) ≤ n`. -/
theorem iInf_natCast_le_iff {p : ℕ → Prop} {f : ℕ → ℕ} {n : ℕ} :
    ⨅ (N : ℕ) (_ : p N), (f N : ℕ∞) ≤ n ↔ ∃ N, p N ∧ f N ≤ n := by
  constructor
  · intro h
    by_contra hne
    simp only [not_exists, not_and, not_le] at hne
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ ⨅ (N : ℕ) (_ : p N), (f N : ℕ∞) :=
      le_iInf₂ fun N hN => Nat.cast_le.2 (hne N hN)
    have h' := hle.trans h
    norm_cast at h'
    omega
  · rintro ⟨N, hN, hle⟩
    exact (iInf₂_le N hN).trans (Nat.cast_le.2 hle)

/-- A minimum `⨅_{N : p N} f(N)` in `ℕ∞` is `∞` iff no `N` satisfies `p`. -/
theorem iInf_natCast_eq_top_iff {p : ℕ → Prop} {f : ℕ → ℕ} :
    ⨅ (N : ℕ) (_ : p N), (f N : ℕ∞) = ⊤ ↔ ∀ N, ¬ p N := by
  rw [iInf₂_eq_top]
  exact forall_congr' fun N => ⟨fun h hN => ENat.natCast_ne_top _ (h hN), fun h hN => (h hN).elim⟩

theorem natCast_sub_one (m : ℕ) : (m : ℕ∞) - 1 = ((m - 1 : ℕ) : ℕ∞) := by
  rw [ENat.natCast_sub, Nat.cast_one]

/-! ### Profiles and rungs -/

namespace Problem

variable {X U : Type*} (P : Problem X U)

/-- `β_a ≤ b ⇔ Λ(a,b)` (the rungs are monotone in `b`). -/
theorem profile_le_iff (a b : ℕ) : P.profile a ≤ b ↔ P.Rung a b :=
  (iInf_natCast_le_iff (p := P.Rung a) (f := id)).trans
    ⟨fun ⟨_, hb', hle⟩ => rung_mono_right P hb' hle, fun h => ⟨b, h, le_rfl⟩⟩

theorem profile_eq_top_iff (a : ℕ) : P.profile a = ⊤ ↔ ∀ b, ¬ P.Rung a b :=
  iInf_natCast_eq_top_iff (f := id)

end Problem

theorem profileOf_le_iff (S : Set (ℕ × ℕ)) (a n : ℕ) :
    profileOf S a ≤ n ↔ ∃ N, (a, N) ∈ S ∧ N - a ≤ n :=
  iInf_natCast_le_iff (f := fun N => N - a)

theorem profileOf_eq_top_iff (S : Set (ℕ × ℕ)) (a : ℕ) :
    profileOf S a = ⊤ ↔ ∀ N, (a, N) ∉ S :=
  iInf_natCast_eq_top_iff (f := fun N => N - a)

/-- Iterating admissibility: `β_a ≤ n ⇒ β_{a+k} ≤ n − k`. -/
theorem IsAdmissibleProfile.le_sub {β : ℕ → ℕ∞} (hβ : IsAdmissibleProfile β) {a n : ℕ}
    (h : β a ≤ n) (k : ℕ) : β (a + k) ≤ ((n - k : ℕ) : ℕ∞) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hne : β (a + k) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) ih
    calc β (a + (k + 1)) = β (a + k + 1) := by rw [Nat.add_succ]
      _ ≤ β (a + k) - 1 := hβ (a + k) hne
      _ ≤ ((n - k : ℕ) : ℕ∞) - 1 := tsub_le_tsub_right ih 1
      _ = ((n - (k + 1) : ℕ) : ℕ∞) := by rw [natCast_sub_one, Nat.sub_sub]

/-! ### Theorem 1.1 -/

variable {X U : Type*} (P : Problem X U)

/-- Theorem 1.1(i): `β(P)` is admissible. -/
theorem profile_admissible : IsAdmissibleProfile P.profile := by
  intro a ha
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ha
  have hΛ : P.Rung a n := (P.profile_le_iff a n).1 hn.ge
  rw [← hn, natCast_sub_one]
  cases n with
  | zero => exact (P.profile_le_iff (a + 1) 0).2 (rung_shift P (rung_succ_right P hΛ))
  | succ m => exact (P.profile_le_iff (a + 1) m).2 (rung_shift P hΛ)

/-- Theorem 1.1(i): `𝒯(P) = U_{β(P)}`. -/
theorem trueRungs_eq_ofProfile : P.trueRungs = ofProfile P.profile := by
  ext ⟨a, N⟩
  exact and_congr Iff.rfl (P.profile_le_iff a (N - a)).symm

/-- Theorem 1.1(ii): for every up-set `S`, `β^S` is admissible and `U_{β^S} = S`. -/
theorem ofProfile_profileOf (S : Set (ℕ × ℕ)) (hS : IsUpSet S) :
    IsAdmissibleProfile (profileOf S) ∧ ofProfile (profileOf S) = S := by
  obtain ⟨hSΩ, hup⟩ := hS
  constructor
  · intro a ha
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ha
    obtain ⟨N, hN, hNn⟩ := (profileOf_le_iff S a n).1 hn.ge
    have haN : a ≤ N := hSΩ hN
    rw [← hn, natCast_sub_one]
    by_cases h : a + 1 ≤ N
    · have hN' : (a + 1, N) ∈ S := hup _ hN (a + 1, N) h ⟨Nat.le_succ a, le_rfl⟩
      exact (profileOf_le_iff S (a + 1) (n - 1)).2 ⟨N, hN', by omega⟩
    · have hN' : (a + 1, a + 1) ∈ S :=
        hup _ hN (a + 1, a + 1) (le_refl (a + 1)) ⟨Nat.le_succ a, by omega⟩
      exact (profileOf_le_iff S (a + 1) (n - 1)).2 ⟨a + 1, hN', by omega⟩
  · ext ⟨a, N⟩
    constructor
    · rintro ⟨haN, hle⟩
      obtain ⟨N', hN', hN'le⟩ := (profileOf_le_iff S a (N - a)).1 hle
      have haN' : a ≤ N' := hSΩ hN'
      have haN2 : a ≤ N := haN
      exact hup _ hN' (a, N) haN ⟨le_rfl, by omega⟩
    · intro h
      exact ⟨hSΩ h, (profileOf_le_iff S a (N - a)).2 ⟨N, h, le_rfl⟩⟩

/-- Theorem 1.1(iii): for every admissible `β`, `U_β` is an up-set and `β^{U_β} = β`. -/
theorem profileOf_ofProfile (β : ℕ → ℕ∞) (hβ : IsAdmissibleProfile β) :
    IsUpSet (ofProfile β) ∧ profileOf (ofProfile β) = β := by
  constructor
  · refine ⟨fun p hp => hp.1, ?_⟩
    rintro ⟨a, N⟩ ⟨_, hle⟩ ⟨a', N'⟩ hq ⟨haa', hNN'⟩
    have hq' : a' ≤ N' := hq
    refine ⟨hq, ?_⟩
    have h := hβ.le_sub hle (a' - a)
    rw [show a + (a' - a) = a' by omega] at h
    exact h.trans (Nat.cast_le.2 (by omega))
  · funext a
    by_cases hβa : β a = ⊤
    · rw [hβa, profileOf_eq_top_iff]
      rintro N ⟨_, hle⟩
      exact ENat.natCast_ne_top _ (top_le_iff.1 (hβa ▸ hle))
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hβa
      refine le_antisymm ?_ (le_iInf₂ fun N hN => hN.2)
      rw [← hn]
      refine (profileOf_le_iff _ a n).2 ⟨a + n, ⟨Nat.le_add_right a n, ?_⟩, by omega⟩
      rw [← hn]
      exact Nat.cast_le.2 (by omega)

/-- By Theorem 1.1, the profile is determined by the true-rung set: `β(P) = β^{𝒯(P)}`. -/
theorem profile_eq_profileOf_trueRungs : P.profile = profileOf P.trueRungs := by
  rw [trueRungs_eq_ofProfile, (profileOf_ofProfile _ (profile_admissible P)).2]

/-- The profile of a principal up-set `↑(0,k)` is `a ↦ k − a` (truncated). -/
theorem profileOf_principalUpSet (k a : ℕ) :
    profileOf (principalUpSet (0, k)) a = ((k - a : ℕ) : ℕ∞) := by
  refine le_antisymm ((profileOf_le_iff _ a _).2 ⟨max k a, ?_, by omega⟩) ?_
  · exact ⟨le_max_right k a, Nat.zero_le a, le_max_left k a⟩
  · refine le_iInf₂ fun N hN => Nat.cast_le.2 ?_
    have h2 : k ≤ N := hN.2.2
    omega

end MPC
