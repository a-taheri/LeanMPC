module

public import LeanMPCTheorems.Ladder.Realisation
public import LeanMPCTheorems.Ladder.Onsets
public import LeanMPCTheorems.Ladder.Profiles

/-!
# Fig. 1: the upper set and its profile

Fig. 1 shows the upper set `{(a,N) ∈ Ω : (2 ≤ a + 1 ∧ 2 ≤ N) ∨ 4 ≤ N}` of the proof of
Theorem 1(d) for `(N_F, N_T) = (2, 4)`. Its profile is `β = (4, 1, 0, 0, …)`.

* `MPC.Fig1.upSet` is the upper set, `MPC.Fig1.upSet_isUpSet` shows that it is one.
* `MPC.Fig1.profileOf_zero`, `MPC.Fig1.profileOf_one`, `MPC.Fig1.profileOf_ge_two`: its profile
  is `β_0 = 4`, `β_1 = 1`, `β_a = 0` for `a ≥ 2`.
* `MPC.fig1`: a finite digraph problem `P` has `𝒯(P) = upSet`, `N_F = 2`, `N_T = 4` and
  `β(P) = (4, 1, 0, 0, …)`.
-/

@[expose] public section

namespace MPC

namespace Fig1

/-- The upper set of Fig. 1: `{(a,N) ∈ Ω : (2 ≤ a + 1 ∧ 2 ≤ N) ∨ 4 ≤ N}`, the upper set of the proof of
Theorem 1(d) for `(N_F, N_T) = (2, 4)`. -/
def upSet : Set (ℕ × ℕ) :=
  {x | x ∈ Omega ∧ ((2 ≤ x.1 + 1 ∧ 2 ≤ x.2) ∨ 4 ≤ x.2)}

theorem upSet_isUpSet : IsUpSet upSet := by
  refine ⟨fun _ hx => hx.1, fun x hx y hy hxy => ⟨hy, ?_⟩⟩
  obtain ⟨hxy1, hxy2⟩ := Prod.le_def.1 hxy
  rcases hx.2 with ⟨hx1, hx2⟩ | hx3
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (by omega)

/-- `β_0 = 4`. -/
theorem profileOf_zero : profileOf upSet 0 = ((4 : ℕ) : ℕ∞) := by
  refine le_antisymm ((profileOf_le_iff _ 0 4).2
    ⟨4, ⟨(by omega : 0 ≤ 4), Or.inr (le_refl 4)⟩, by omega⟩) ?_
  refine le_iInf₂ fun N hN => Nat.cast_le.2 ?_
  rcases hN.2 with ⟨h1, -⟩ | h4
  · have h1' : 2 ≤ 0 + 1 := h1
    omega
  · have h4' : 4 ≤ N := h4
    omega

/-- `β_1 = 1`. -/
theorem profileOf_one : profileOf upSet 1 = ((1 : ℕ) : ℕ∞) := by
  refine le_antisymm ((profileOf_le_iff _ 1 1).2
    ⟨2, ⟨(by omega : 1 ≤ 2), Or.inl ⟨(by omega : 2 ≤ 1 + 1), le_refl 2⟩⟩, by omega⟩) ?_
  refine le_iInf₂ fun N hN => Nat.cast_le.2 ?_
  rcases hN.2 with ⟨-, h2⟩ | h4
  · have h2' : 2 ≤ N := h2
    omega
  · have h4' : 4 ≤ N := h4
    omega

/-- `β_a = 0` for `a ≥ 2`. -/
theorem profileOf_ge_two (a : ℕ) (ha : 2 ≤ a) : profileOf upSet a = ((0 : ℕ) : ℕ∞) := by
  refine le_antisymm ((profileOf_le_iff _ a 0).2
    ⟨a, ⟨le_refl a, Or.inl ⟨(by omega : 2 ≤ a + 1), ha⟩⟩, by omega⟩) ?_
  exact le_iInf₂ fun N _ => Nat.cast_le.2 (Nat.zero_le _)

end Fig1

/-- Fig. 1: some finite digraph problem `P` has `𝒯(P)` equal to the upper set of Fig. 1, onsets
`N_F = 2` and `N_T = 4`, and profile `β(P) = (4, 1, 0, 0, …)`. -/
theorem fig1 :
    ∃ (V : Type) (_ : Fintype V) (E : V → V → Prop) (T : Set V),
      (Digraph.problem V E T).trueRungs = Fig1.upSet ∧
      (Digraph.problem V E T).onsetS = 2 ∧ (Digraph.problem V E T).onsetT = 4 ∧
      (Digraph.problem V E T).profile 0 = ((4 : ℕ) : ℕ∞) ∧
      (Digraph.problem V E T).profile 1 = ((1 : ℕ) : ℕ∞) ∧
      ∀ a : ℕ, 2 ≤ a → (Digraph.problem V E T).profile a = ((0 : ℕ) : ℕ∞) := by
  obtain ⟨V, hV, E, T, hT⟩ := realisation Fig1.upSet Fig1.upSet_isUpSet
  have hβ : ∀ a, (Digraph.problem V E T).profile a = profileOf Fig1.upSet a := fun a => by
    rw [profile_eq_profileOf_trueRungs, hT]
  have hS : ∀ (N : ℕ) [NeZero N], (Digraph.problem V E T).ShiftProp N ↔ 2 ≤ N := by
    intro N _
    rw [← rung_iff_shiftProp, hT]
    show N - 1 ≤ N ∧ ((2 ≤ N - 1 + 1 ∧ 2 ≤ N) ∨ 4 ≤ N) ↔ 2 ≤ N
    constructor
    · rintro ⟨-, ⟨-, h⟩ | h⟩ <;> omega
    · intro h
      exact ⟨by omega, Or.inl ⟨by omega, h⟩⟩
  have hW : ∀ N : ℕ, (Digraph.problem V E T).WTC N ↔ 4 ≤ N := by
    intro N
    rw [← rung_zero_iff_wtc, hT]
    show 0 ≤ N ∧ ((2 ≤ 0 + 1 ∧ 2 ≤ N) ∨ 4 ≤ N) ↔ 4 ≤ N
    constructor
    · rintro ⟨-, ⟨h, -⟩ | h⟩ <;> omega
    · intro h
      exact ⟨Nat.zero_le N, Or.inr h⟩
  refine ⟨V, hV, E, T, hT,
    onsetS_eq_of _ ((hS 2).2 le_rfl) fun N _ hN h => Nat.not_le.2 hN ((hS N).1 h),
    onsetT_eq_of _ (by norm_num) ((hW 4).2 le_rfl) fun N _ hN h => Nat.not_le.2 hN ((hW N).1 h),
    by rw [hβ, Fig1.profileOf_zero], by rw [hβ, Fig1.profileOf_one],
    fun a ha => by rw [hβ, Fig1.profileOf_ge_two a ha]⟩

end MPC
