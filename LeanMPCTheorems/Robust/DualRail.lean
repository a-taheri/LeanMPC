module

public import LeanMPCTheorems.Robust.Finite

/-!
# The dual-rail system of a Boolean network (D5.3); Theorem 5.4b

* D5.3: DNF terms (`DualRail.Term`, `DualRail.Sat`), presentations (`DualRail.Presentation`),
  `rails`, `enc` and the dual-rail system `DualRail.system G P b₀`.
* D5.3 (presentations): `DualRail.exists_presentation` — the minterms of `G` form a DNF
  presentation.
* Theorem 5.4b: `DualRail.cpre_enc`, `DualRail.orbit`, `DualRail.rsf_iff`.
-/

@[expose] public section

namespace MPC

namespace DualRail

open Finset

variable {m : ℕ}

/-- D5.3: a DNF term is a pair `(A, B)` of finsets of `Fin m` (the condition `A ∪ B ≠ ∅` is part
of `Presentation`). -/
abbrev Term (m : ℕ) : Type :=
  Finset (Fin m) × Finset (Fin m)

/-- D5.3: `b` satisfies `t = (A,B)` if `b_l = true` for `l ∈ A` and `b_l = false` for `l ∈ B`. -/
def Sat (b : Fin m → Bool) (t : Term m) : Prop :=
  (∀ l ∈ t.1, b l = true) ∧ ∀ l ∈ t.2, b l = false

/-- D5.3: a DNF presentation of `G`: finite sets of terms `Pos_j` and `Neg_j` (each term with
`A ∪ B ≠ ∅`) such that `G(b)_j = true ⇔ b` satisfies some `t ∈ Pos_j`, and
`G(b)_j = false ⇔ b` satisfies some `t ∈ Neg_j`. -/
structure Presentation (G : (Fin m → Bool) → (Fin m → Bool)) where
  /-- the terms `Pos_j` -/
  pos : Fin m → Finset (Term m)
  /-- the terms `Neg_j` -/
  neg : Fin m → Finset (Term m)
  /-- every term of `Pos_j` has `A ∪ B ≠ ∅` -/
  pos_term : ∀ j, ∀ t ∈ pos j, t.1 ∪ t.2 ≠ ∅
  /-- every term of `Neg_j` has `A ∪ B ≠ ∅` -/
  neg_term : ∀ j, ∀ t ∈ neg j, t.1 ∪ t.2 ≠ ∅
  /-- `G(b)_j = true ⇔ b` satisfies some `t ∈ Pos_j` -/
  pos_iff : ∀ b j, G b j = true ↔ ∃ t ∈ pos j, Sat b t
  /-- `G(b)_j = false ⇔ b` satisfies some `t ∈ Neg_j` -/
  neg_iff : ∀ b j, G b j = false ↔ ∃ t ∈ neg j, Sat b t

/-- The minterm of `b`: `({l : b_l = true}, {l : b_l = false})`. -/
def minterm (b : Fin m → Bool) : Term m :=
  (univ.filter fun l => b l = true, univ.filter fun l => b l = false)

/-- D5.3: `rails(A,B) = { (l,true) : l ∈ A } ∪ { (l,false) : l ∈ B }`. -/
def rails (t : Term m) : Finset (Fin m × Bool) :=
  t.1.image (fun l => (l, true)) ∪ t.2.image (fun l => (l, false))

/-- D5.3: `enc(b) = { (l, b_l) : l < m }`. -/
def enc (b : Fin m → Bool) : Finset (Fin m × Bool) :=
  univ.image fun l => (l, b l)

/-- D5.3: the successor sets of the dual-rail system:
`succ((j,true)) = { rails(t) : t ∈ Pos_j }` and `succ((j,false)) = { rails(t) : t ∈ Neg_j }`. -/
def succSets {G : (Fin m → Bool) → (Fin m → Bool)} (P : Presentation G) :
    Fin m × Bool → Finset (Finset (Fin m × Bool))
  | (j, true) => (P.pos j).image rails
  | (j, false) => (P.neg j).image rails

theorem rails_nonempty {t : Term m} (ht : t.1 ∪ t.2 ≠ ∅) : (rails t).Nonempty := by
  obtain ⟨l, hl⟩ := nonempty_iff_ne_empty.2 ht
  rcases mem_union.1 hl with h | h
  · exact ⟨(l, true), mem_union_left _ (mem_image_of_mem _ h)⟩
  · exact ⟨(l, false), mem_union_right _ (mem_image_of_mem _ h)⟩

/-- D5.3: the dual-rail system `DR` of `G` (with presentation `P`) and `X_f = enc(b₀)`. -/
def system (G : (Fin m → Bool) → (Fin m → Bool)) (P : Presentation G) (b₀ : Fin m → Bool) :
    FinRobust (Fin m × Bool) where
  succ := succSets P
  ne := by
    rintro ⟨j, v⟩ S hS
    cases v
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hS
      exact rails_nonempty (P.neg_term j t ht)
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 hS
      exact rails_nonempty (P.pos_term j t ht)
  Xf := enc b₀

theorem mem_enc {b : Fin m → Bool} {s : Fin m × Bool} : s ∈ enc b ↔ s.2 = b s.1 := by
  constructor
  · intro h
    obtain ⟨l, -, rfl⟩ := mem_image.1 h
    rfl
  · intro h
    exact mem_image.2 ⟨s.1, mem_univ _, Prod.ext rfl h.symm⟩

theorem rails_subset_enc {b : Fin m → Bool} {t : Term m} : rails t ⊆ enc b ↔ Sat b t := by
  simp only [rails, union_subset_iff, image_subset_iff, mem_enc, Sat]
  exact and_congr (forall₂_congr fun _ _ => eq_comm) (forall₂_congr fun _ _ => eq_comm)

theorem enc_injective : Function.Injective (enc (m := m)) := by
  intro b b' h
  funext l
  have : (l, b l) ∈ enc b' := h ▸ mem_enc.2 rfl
  exact mem_enc.1 this

theorem sat_minterm {b b' : Fin m → Bool} : Sat b (minterm b') ↔ b = b' := by
  constructor
  · rintro ⟨h1, h2⟩
    funext l
    cases hb' : b' l
    · exact h2 l (by simp [minterm, hb'])
    · exact h1 l (by simp [minterm, hb'])
  · rintro rfl
    exact ⟨fun l hl => by simpa [minterm] using hl, fun l hl => by simpa [minterm] using hl⟩

/-- D5.3: every `G` has a DNF presentation; the minterms of `G` form one:
`Pos_j = { minterm(b) : G(b)_j = true }` and `Neg_j = { minterm(b) : G(b)_j = false }`. -/
theorem exists_presentation [NeZero m] (G : (Fin m → Bool) → (Fin m → Bool)) :
    ∃ P : Presentation G, ∀ j,
      P.pos j = (univ.filter fun b => G b j = true).image minterm ∧
        P.neg j = (univ.filter fun b => G b j = false).image minterm := by
  have hterm : ∀ b : Fin m → Bool, (minterm b).1 ∪ (minterm b).2 ≠ ∅ := by
    intro b
    refine nonempty_iff_ne_empty.1 ⟨0, ?_⟩
    cases h : b 0 <;> simp [minterm, h]
  refine ⟨⟨fun j => (univ.filter fun b => G b j = true).image minterm,
    fun j => (univ.filter fun b => G b j = false).image minterm,
    fun j t ht => ?_, fun j t ht => ?_, fun b j => ?_, fun b j => ?_⟩, fun j => ⟨rfl, rfl⟩⟩
  · obtain ⟨b, -, rfl⟩ := mem_image.1 ht
    exact hterm b
  · obtain ⟨b, -, rfl⟩ := mem_image.1 ht
    exact hterm b
  · constructor
    · intro h
      exact ⟨minterm b, mem_image.2 ⟨b, by simp [h], rfl⟩, sat_minterm.2 rfl⟩
    · rintro ⟨t, ht, hsat⟩
      obtain ⟨b', hb', rfl⟩ := mem_image.1 ht
      rw [sat_minterm.1 hsat]
      exact (mem_filter.1 hb').2
  · constructor
    · intro h
      exact ⟨minterm b, mem_image.2 ⟨b, by simp [h], rfl⟩, sat_minterm.2 rfl⟩
    · rintro ⟨t, ht, hsat⟩
      obtain ⟨b', hb', rfl⟩ := mem_image.1 ht
      rw [sat_minterm.1 hsat]
      exact (mem_filter.1 hb').2

variable {G : (Fin m → Bool) → (Fin m → Bool)}

/-- Theorem 5.4b: `CPre(enc b) = enc(G b)` for every `b`. -/
theorem cpre_enc [NeZero m] (P : Presentation G) (b₀ b : Fin m → Bool) :
    (system G P b₀).cpre (enc b) = enc (G b) := by
  ext ⟨j, v⟩
  rw [FinRobust.mem_cpre, mem_enc]
  show (∃ S ∈ succSets P (j, v), S ⊆ enc b) ↔ v = G b j
  cases v
  · simp only [succSets, mem_image, exists_exists_and_eq_and, rails_subset_enc]
    rw [← P.neg_iff]
    exact eq_comm
  · simp only [succSets, mem_image, exists_exists_and_eq_and, rails_subset_enc]
    rw [← P.pos_iff]
    exact eq_comm

/-- Theorem 5.4b: `X_N = enc(G^N(b₀))` for every `N`. -/
theorem orbit [NeZero m] (P : Presentation G) (b₀ : Fin m → Bool) (N : ℕ) :
    (system G P b₀).feas N = enc (G^[N] b₀) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [FinRobust.feas_succ, ih, cpre_enc, Function.iterate_succ_apply']

/-- Theorem 5.4b: `(∃ N ≥ 1, RSF_N) ⇔` the orbit `(G^N(b₀))_N` is eventually constant. -/
theorem rsf_iff [NeZero m] (P : Presentation G) (b₀ : Fin m → Bool) :
    (∃ (N : ℕ) (_ : NeZero N), (system G P b₀).RSF N) ↔
      ∃ K, ∀ N, K ≤ N → G^[N] b₀ = G^[K] b₀ := by
  rw [FinRobust.rsf_iff_eventuallyConst]
  simp only [orbit]
  exact exists_congr fun K => forall₂_congr fun N _ => enc_injective.eq_iff

end DualRail

end MPC
