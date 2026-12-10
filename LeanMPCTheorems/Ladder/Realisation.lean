module

public import LeanMPCTheorems.Ladder.Onsets
public import Mathlib.Tactic.TFAE
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Theorems 1.2 and 1.3, and Theorem 1.4(iii) (realisation by finite digraphs)

* `MPC.realisation` (Theorem 1.2): every up-set `U ⊆ Ω` is `𝒯(P)` of a finite digraph problem.
* `MPC.rung_implication_iff` (Theorem 1.3): for `p, q ∈ Ω`, `p ≤ q` iff `p ∈ 𝒯(P) ⇒ q ∈ 𝒯(P)`
  for every problem, iff the same holds for every finite digraph problem.
* `MPC.onset_pair_realised` (Theorem 1.4(iii)): every admissible pair `(N_S, N_T)` is realised by
  a finite digraph problem. It lives in this module, not in `Ladder/Onsets.lean`, because its
  proof uses Theorem 1.2.

**Construction.** Let `β = β^U` (Theorem 1.1). If `β ≡ ∞`, then `U = ∅` and the 2-cycle realises
it. Otherwise `β_a = 0` for large `a`, and `U` is realised by the disjoint union, over the
columns `a` with `β_a ≥ 1`, of a *path gadget* whose rung `Λ(j,b)` fails exactly when `j ≤ a`
and (`β_a = ∞` or `j + b < a + β_a`). The gadget is a path `v_M → ⋯ → v_0 ∈ T` with shortcuts
`v_d → w` (`w ∈ T` with a self-loop) for `d > a`, and, when `β_a = ∞`, a source `r` with a
self-loop and an edge `r → v_M`.
-/

@[expose] public section

namespace MPC

namespace Digraph

section Loops

variable {V : Type*} [Fintype V] {E : V → V → Prop} {T : Set V}

/-- A vertex with a self-loop that lies in `X_a` also lies in `X_{a+1}`. -/
theorem mem_feasible_succ_of_loop {s : V} (hs : E s s) {a : ℕ}
    (h : s ∈ (problem V E T).feasible a) : s ∈ (problem V E T).feasible (a + 1) :=
  (mem_feasible_succ_iff E T).2 ⟨s, hs, h⟩

/-- A vertex with a self-loop lies in every `R_b`. -/
theorem mem_reach_of_loop {s : V} (hs : E s s) (b : ℕ) : s ∈ (problem V E T).reach b := by
  induction b with
  | zero => exact Set.mem_univ s
  | succ b ih => exact (mem_reach_succ_iff E T).2 ⟨s, ih, hs⟩

/-- A terminal vertex with a self-loop lies in every `X_a`. -/
theorem mem_feasible_of_loop {s : V} (hs : E s s) (hT : s ∈ T) (a : ℕ) :
    s ∈ (problem V E T).feasible a := by
  induction a with
  | zero => rw [feasible_zero]; exact hT
  | succ a ih => exact mem_feasible_succ_of_loop hs ih

/-- If `Λ(a,b) ⇔ β_a ≤ b` for all `a, b`, then `𝒯 = U_β`. -/
theorem _root_.MPC.trueRungs_eq_ofProfile_of {X U : Type*} {P : Problem X U} {β : ℕ → ℕ∞}
    (h : ∀ a b, P.Rung a b ↔ β a ≤ b) : P.trueRungs = ofProfile β := by
  ext ⟨a, N⟩
  exact and_congr_right fun _ => h a (N - a)

end Loops

/-! ### Disjoint unions -/

section Union

variable {ι W : Type*} [Fintype ι] [Fintype W] (G : ι → W → W → Prop) (Tf : ι → Set W)

/-- The edges of the disjoint union `⨆ i, (W, G i, Tf i)` on `ι × W`. -/
def unionE (p q : ι × W) : Prop :=
  p.1 = q.1 ∧ G p.1 p.2 q.2

/-- The terminal set of the disjoint union. -/
def unionT : Set (ι × W) :=
  {p | p.2 ∈ Tf p.1}

theorem union_mem_feasible (a : ℕ) (i : ι) (v : W) :
    (i, v) ∈ (problem (ι × W) (unionE G) (unionT Tf)).feasible a ↔
      v ∈ (problem W (G i) (Tf i)).feasible a := by
  induction a generalizing i v with
  | zero => rw [feasible_zero, feasible_zero]; rfl
  | succ a ih =>
    rw [mem_feasible_succ_iff, mem_feasible_succ_iff]
    constructor
    · rintro ⟨⟨j, w⟩, ⟨hij, hE⟩, hu⟩
      simp only at hij
      subst hij
      exact ⟨w, hE, (ih i w).1 hu⟩
    · rintro ⟨w, hE, hu⟩
      exact ⟨(i, w), ⟨rfl, hE⟩, (ih i w).2 hu⟩

theorem union_mem_reach (b : ℕ) (i : ι) (v : W) :
    (i, v) ∈ (problem (ι × W) (unionE G) (unionT Tf)).reach b ↔
      v ∈ (problem W (G i) (Tf i)).reach b := by
  induction b generalizing i v with
  | zero => exact ⟨fun _ => Set.mem_univ v, fun _ => Set.mem_univ (i, v)⟩
  | succ b ih =>
    rw [mem_reach_succ_iff, mem_reach_succ_iff]
    constructor
    · rintro ⟨⟨j, w⟩, hw, hji, hE⟩
      simp only at hji
      subst hji
      exact ⟨w, (ih j w).1 hw, hE⟩
    · rintro ⟨w, hw, hE⟩
      exact ⟨(i, w), (ih i w).2 hw, rfl, hE⟩

/-- A rung holds for a disjoint union iff it holds for every component. -/
theorem union_rung_iff (a b : ℕ) :
    (problem (ι × W) (unionE G) (unionT Tf)).Rung a b ↔ ∀ i, (problem W (G i) (Tf i)).Rung a b := by
  simp only [rung_iff]
  constructor
  · intro h i v hv hX
    exact (union_mem_feasible G Tf _ i v).1
      (h (i, v) ((union_mem_reach G Tf b i v).2 hv) ((union_mem_feasible G Tf a i v).2 hX))
  · rintro h ⟨i, v⟩ hs hX
    exact (union_mem_feasible G Tf _ i v).2
      (h i v ((union_mem_reach G Tf b i v).1 hs) ((union_mem_feasible G Tf a i v).1 hX))

end Union

/-! ### The path gadget -/

namespace Gadget

/-- Vertices of the gadget: `inl d` is `v_d` (`d ≤ L`), `inr false` is `w`, `inr true` is `r`. -/
abbrev Vtx (L : ℕ) : Type :=
  Fin (L + 1) ⊕ Bool

/-- Edges of the gadget with parameters `x ≤ M ≤ L` and `inf`: `v_{d+1} → v_d` and `v_d → w`
for `x < d` (both for `d ≤ M`); `w → w`; `r → r`; and `r → v_M` if `inf`. -/
def E (x M : ℕ) (inf : Prop) {L : ℕ} : Vtx L → Vtx L → Prop
  | .inl d, .inl e => d.val ≤ M ∧ d.val = e.val + 1
  | .inl d, .inr false => d.val ≤ M ∧ x < d.val
  | .inl _, .inr true => False
  | .inr false, t => t = .inr false
  | .inr true, .inr true => True
  | .inr true, .inr false => False
  | .inr true, .inl e => inf ∧ e.val = M

/-- Terminal set of the gadget: `{v_0, w}`. -/
def T (L : ℕ) : Set (Vtx L) :=
  {.inl 0, .inr false}

variable {x M L : ℕ} {inf : Prop}

theorem w_loop : E x M inf (L := L) (.inr false) (.inr false) := rfl

theorem r_loop : E x M inf (L := L) (.inr true) (.inr true) := trivial

theorem w_mem_feasible (a : ℕ) :
    (.inr false : Vtx L) ∈ (problem (Vtx L) (E x M inf) (T L)).feasible a :=
  mem_feasible_of_loop w_loop (by simp [T]) a

/-- `v_d ∈ X_a ⇔ d ≤ M ∧ (a = d ∨ (x < d ∧ a ≥ 1))`. -/
theorem v_mem_feasible (a : ℕ) (d : Fin (L + 1)) :
    (.inl d : Vtx L) ∈ (problem (Vtx L) (E x M inf) (T L)).feasible a ↔
      d.val ≤ M ∧ (a = d.val ∨ (x < d.val ∧ 1 ≤ a)) := by
  induction a generalizing d with
  | zero =>
    rw [feasible_zero]
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
      or_false, Fin.ext_iff, Fin.val_zero]
    omega
  | succ a ih =>
    rw [mem_feasible_succ_iff]
    constructor
    · rintro ⟨u, hE, hu⟩
      rcases u with e | (_ | _)
      · have := (ih e).1 hu
        simp only [E] at hE
        omega
      · simp only [E] at hE
        omega
      · exact hE.elim
    · rintro ⟨hdM, h⟩
      by_cases hxd : x < d.val
      · exact ⟨.inr false, ⟨hdM, hxd⟩, w_mem_feasible a⟩
      · have had : a + 1 = d.val := by omega
        refine ⟨.inl ⟨a, by omega⟩, ⟨hdM, had.symm⟩, (ih _).2 ⟨by simp only; omega, Or.inl rfl⟩⟩

/-- For `M ≤ L`: `v_d ∈ R_b ⇔ b = 0 ∨ (d ≤ M ∧ (inf ∨ d + b ≤ M))`. -/
theorem v_mem_reach (hML : M ≤ L) (b : ℕ) (d : Fin (L + 1)) :
    (.inl d : Vtx L) ∈ (problem (Vtx L) (E x M inf) (T L)).reach b ↔
      b = 0 ∨ (d.val ≤ M ∧ (inf ∨ d.val + b ≤ M)) := by
  induction b generalizing d with
  | zero => exact iff_of_true (Set.mem_univ _) (Or.inl rfl)
  | succ b ih =>
    rw [mem_reach_succ_iff]
    constructor
    · rintro ⟨u, hu, hE⟩
      rcases u with e | (_ | _)
      · simp only [E] at hE
        rcases (ih e).1 hu with h | ⟨h1, h2 | h2⟩
        · exact Or.inr ⟨by omega, Or.inr (by omega)⟩
        · exact Or.inr ⟨by omega, Or.inl h2⟩
        · exact Or.inr ⟨by omega, Or.inr (by omega)⟩
      · exact absurd hE (by simp [E])
      · simp only [E] at hE
        exact Or.inr ⟨by omega, Or.inl hE.1⟩
    · rintro (h | ⟨hdM, hinf | hle⟩)
      · omega
      · by_cases hdM' : d.val < M
        · exact ⟨.inl ⟨d.val + 1, by omega⟩, (ih _).2 (Or.inr ⟨by simp only; omega, Or.inl hinf⟩),
            ⟨by simp only; omega, rfl⟩⟩
        · exact ⟨.inr true, mem_reach_of_loop r_loop b, hinf, by omega⟩
      · exact ⟨.inl ⟨d.val + 1, by omega⟩, (ih _).2 (Or.inr ⟨by simp only; omega,
          Or.inr (by simp only; omega)⟩), ⟨by simp only; omega, rfl⟩⟩

/-- The rungs of the gadget (`x ≤ M ≤ L`): `Λ(a,b) ⇔ ¬(a ≤ x ∧ (inf ∨ a + b ≤ M))`. -/
theorem rung_iff (hxM : x ≤ M) (hML : M ≤ L) (a b : ℕ) :
    (problem (Vtx L) (E x M inf) (T L)).Rung a b ↔ ¬ (a ≤ x ∧ (inf ∨ a + b ≤ M)) := by
  rw [Digraph.rung_iff]
  constructor
  · rintro h ⟨hax, hc⟩
    have hs := h (.inl ⟨a, by omega⟩)
      ((v_mem_reach hML b _).2 (Or.inr ⟨by simp only; omega, hc⟩))
      ((v_mem_feasible a _).2 ⟨by simp only; omega, Or.inl rfl⟩)
    have := (v_mem_feasible (a + 1) _).1 hs
    simp only at this
    omega
  · intro hn s hs hX
    rcases s with d | (_ | _)
    · rw [v_mem_feasible] at hX ⊢
      rw [v_mem_reach hML] at hs
      by_cases hxd : x < d.val
      · exact ⟨hX.1, Or.inr ⟨hxd, by omega⟩⟩
      · exfalso
        have had : a = d.val := by omega
        rcases hs with hb | ⟨_, hc⟩
        · exact hn ⟨by omega, Or.inr (by omega)⟩
        · exact hn ⟨by omega, had ▸ hc⟩
    · exact mem_feasible_succ_of_loop w_loop hX
    · exact mem_feasible_succ_of_loop r_loop hX

end Gadget

/-! ### The 2-cycle -/

namespace Cycle

/-- The 2-cycle on `Bool`: `false → true → false`. -/
def E (x y : Bool) : Prop :=
  x ≠ y

/-- Terminal set `{false}`. -/
def T : Set Bool :=
  {false}

theorem mem_feasible (a : ℕ) (x : Bool) :
    x ∈ (problem Bool E T).feasible a ↔ x.toNat = a % 2 := by
  induction a generalizing x with
  | zero =>
    rw [feasible_zero]
    cases x <;> simp [T]
  | succ a ih =>
    rw [mem_feasible_succ_iff]
    constructor
    · rintro ⟨u, hE, hu⟩
      have := (ih u).1 hu
      cases x <;> cases u <;> simp_all [E] <;> omega
    · intro h
      refine ⟨!x, by cases x <;> simp [E], (ih _).2 ?_⟩
      cases x <;>
        simp only [Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true] at h ⊢ <;>
        omega

theorem mem_reach (b : ℕ) (x : Bool) : x ∈ (problem Bool E T).reach b := by
  induction b generalizing x with
  | zero => exact Set.mem_univ x
  | succ b ih => exact (mem_reach_succ_iff E T).2 ⟨!x, ih _, by cases x <;> simp [E]⟩

/-- No rung of the 2-cycle holds. -/
theorem not_rung (a b : ℕ) : ¬ (problem Bool E T).Rung a b := by
  rw [Digraph.rung_iff]
  intro h
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
  · have := (mem_feasible (a + 1) false).1 (h false (mem_reach b false)
      ((mem_feasible a false).2 (by simp [h0])))
    simp at this
    omega
  · have := (mem_feasible (a + 1) true).1 (h true (mem_reach b true)
      ((mem_feasible a true).2 (by simp [h1])))
    simp at this
    omega

end Cycle

end Digraph

/-! ### Theorem 1.2 -/

/-- Every admissible profile is the profile of a finite digraph problem:
`Λ(a,b) ⇔ β_a ≤ b` for all `a, b`. -/
theorem exists_digraph_rung_iff (β : ℕ → ℕ∞) (hβ : IsAdmissibleProfile β) :
    ∃ (V : Type) (_ : Fintype V) (E : V → V → Prop) (T : Set V),
      ∀ a b : ℕ, (Digraph.problem V E T).Rung a b ↔ β a ≤ b := by
  by_cases hall : ∀ a, β a = ⊤
  · refine ⟨Bool, inferInstance, Digraph.Cycle.E, Digraph.Cycle.T, fun a b => ?_⟩
    rw [hall a]
    exact iff_of_false (Digraph.Cycle.not_rung a b) (by simp)
  obtain ⟨a₀, ha₀⟩ := not_forall.1 hall
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ha₀
  have hex : ∃ K, β K = 0 :=
    ⟨a₀ + n, nonpos_iff_eq_zero.1 (by simpa using hβ.le_sub (a := a₀) (n := n) hn.ge n)⟩
  classical
  set K := Nat.find hex with hKdef
  have hK : β K = 0 := Nat.find_spec hex
  have hlt : ∀ a, a < K → β a ≠ 0 := fun a ha => Nat.find_min hex ha
  have hge : ∀ a, K ≤ a → β a = 0 := fun a ha => by
    have h := hβ.le_sub (a := K) (n := 0) (by simp [hK]) (a - K)
    rw [Nat.add_sub_cancel' ha] at h
    simpa using h
  set M : Fin K → ℕ := fun i => i.val + ((β i).toNat - 1) with hMdef
  set L : ℕ := ∑ i, M i with hLdef
  have hML : ∀ i, M i ≤ L := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (M j)) (Finset.mem_univ i)
  refine ⟨Fin K × Digraph.Gadget.Vtx L, inferInstance,
    Digraph.unionE (fun i => Digraph.Gadget.E i.val (M i) (β i = ⊤)),
    Digraph.unionT (fun _ => Digraph.Gadget.T L), fun a b => ?_⟩
  rw [Digraph.union_rung_iff]
  refine (forall_congr' fun i =>
    Digraph.Gadget.rung_iff (Nat.le_add_right _ _) (hML i) a b).trans ?_
  constructor
  · intro h
    by_contra hab
    have hba : (b : ℕ∞) < β a := not_le.1 hab
    have ha : a < K := by
      by_contra haK
      rw [hge a (by omega)] at hba
      exact absurd hba (by simp)
    refine h ⟨a, ha⟩ ⟨le_rfl, ?_⟩
    rcases eq_or_ne (β a) ⊤ with htop | hne
    · exact Or.inl htop
    · right
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
      rw [← hm] at hba
      have hbm : b < m := by exact_mod_cast hba
      show a + b ≤ a + ((β a).toNat - 1)
      rw [← hm, ENat.toNat_natCast]
      omega
  · rintro hb i ⟨hai, hc⟩
    have hi := hβ.le_sub (a := a) (n := b) hb (i - a)
    rw [Nat.add_sub_cancel' hai] at hi
    have hne : β i ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hi
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
    have h0 := hlt i i.isLt
    rw [← hm] at h0 hi
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h => h0 (by simp [h])
    have hmb : m ≤ b - (i - a) := by exact_mod_cast hi
    rcases hc with htop | hle
    · exact hne htop
    · rw [← hm, ENat.toNat_natCast] at hle
      omega

/-- Theorem 1.2 (realisation): for every up-set `U ⊆ Ω` there is a finite digraph problem `P`
with `𝒯(P) = U`. -/
theorem realisation (S : Set (ℕ × ℕ)) (hS : IsUpSet S) :
    ∃ (V : Type) (_ : Fintype V) (E : V → V → Prop) (T : Set V),
      (Digraph.problem V E T).trueRungs = S := by
  obtain ⟨hadm, hS'⟩ := ofProfile_profileOf S hS
  obtain ⟨V, _, E, T, h⟩ := exists_digraph_rung_iff (profileOf S) hadm
  exact ⟨V, inferInstance, E, T, (trueRungs_eq_ofProfile_of h).trans hS'⟩

/-! ### Theorem 1.3 -/

/-- Theorem 1.3 (no further implications): for `p, q ∈ Ω` the following are equivalent:
(i) `p ≤ q`; (ii) for every problem `P` (over types in `Type`), `p ∈ 𝒯(P) ⇒ q ∈ 𝒯(P)`;
(iii) for every finite digraph problem `P`, `p ∈ 𝒯(P) ⇒ q ∈ 𝒯(P)`. -/
theorem rung_implication_iff (p q : ℕ × ℕ) (hp : p ∈ Omega) (hq : q ∈ Omega) :
    List.TFAE [p ≤ q,
      ∀ (X U : Type) (P : Problem X U), p ∈ P.trueRungs → q ∈ P.trueRungs,
      ∀ (V : Type) [Fintype V] (E : V → V → Prop) (T : Set V),
        p ∈ (Digraph.problem V E T).trueRungs → q ∈ (Digraph.problem V E T).trueRungs] := by
  tfae_have 1 → 2 := fun hpq X U P hP => (trueRungs_isUpSet P).2 p hP q hq hpq
  tfae_have 2 → 3 := fun h V _ E T => h V V (Digraph.problem V E T)
  tfae_have 3 → 1 := by
    intro h
    obtain ⟨V, _, E, T, hT⟩ := realisation (principalUpSet p) (principalUpSet_isUpSet p)
    have hpT : p ∈ (Digraph.problem V E T).trueRungs := by
      rw [hT]
      exact ⟨hp, le_rfl⟩
    have hqT := h V E T hpT
    rw [hT] at hqT
    exact hqT.2
  tfae_finish

/-! ### Theorem 1.4(iii) -/

/-- Theorem 1.4(iii): let `p, q ∈ ℕ∞` with `1 ≤ p ≤ q` and `(p = 1 ⇒ q = 1)`. Then some finite
digraph problem has `N_S = p` and `N_T = q`. -/
theorem onset_pair_realised (p q : ℕ∞) (hp : 1 ≤ p) (hpq : p ≤ q) (h1 : p = 1 → q = 1) :
    ∃ (V : Type) (_ : Fintype V) (E : V → V → Prop) (T : Set V),
      (Digraph.problem V E T).onsetS = p ∧ (Digraph.problem V E T).onsetT = q := by
  set S : Set (ℕ × ℕ) :=
    {x | x ∈ Omega ∧ ((p ≤ ((x.1 + 1 : ℕ) : ℕ∞) ∧ p ≤ (x.2 : ℕ∞)) ∨ q ≤ (x.2 : ℕ∞))} with hSdef
  have hS : IsUpSet S := by
    refine ⟨fun _ hx => hx.1, fun x hx y hy hxy => ⟨hy, ?_⟩⟩
    obtain ⟨hxy1, hxy2⟩ := Prod.le_def.1 hxy
    rcases hx.2 with ⟨hx1, hx2⟩ | hx3
    · exact Or.inl ⟨hx1.trans (Nat.cast_le.2 (by omega)), hx2.trans (Nat.cast_le.2 hxy2)⟩
    · exact Or.inr (hx3.trans (Nat.cast_le.2 hxy2))
  obtain ⟨V, _, E, T, hT⟩ := realisation S hS
  set P := Digraph.problem V E T with hP
  have hSN : ∀ (N : ℕ) [NeZero N], P.ShiftProp N ↔ p ≤ N := fun N _ => by
    rw [← rung_iff_shiftProp, hT]
    have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
    show N - 1 ≤ N ∧ ((p ≤ ((N - 1 + 1 : ℕ) : ℕ∞) ∧ p ≤ (N : ℕ∞)) ∨ q ≤ (N : ℕ∞)) ↔ p ≤ N
    rw [Nat.sub_add_cancel hN]
    constructor
    · rintro ⟨-, ⟨h, -⟩ | h⟩
      · exact h
      · exact hpq.trans h
    · intro h
      exact ⟨Nat.sub_le N 1, Or.inl ⟨h, h⟩⟩
  have hTN : ∀ N : ℕ, 1 ≤ N → (P.WTC N ↔ q ≤ N) := fun N hN => by
    rw [← rung_zero_iff_wtc, hT]
    show 0 ≤ N ∧ ((p ≤ ((0 + 1 : ℕ) : ℕ∞) ∧ p ≤ (N : ℕ∞)) ∨ q ≤ (N : ℕ∞)) ↔ q ≤ N
    constructor
    · rintro ⟨-, ⟨h, -⟩ | h⟩
      · have hp1 : p = 1 := le_antisymm (by simpa using h) hp
        rw [h1 hp1]
        exact_mod_cast hN
      · exact h
    · intro h
      exact ⟨Nat.zero_le N, Or.inr h⟩
  refine ⟨V, inferInstance, E, T, le_antisymm ?_ (le_onsetS P fun N _ h => (hSN N).1 h),
    le_antisymm ?_ (le_onsetT P fun N hN h => (hTN N hN).1 h)⟩
  · rcases eq_or_ne p ⊤ with htop | hne
    · rw [htop]
      exact le_top
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
      have hm1 : 1 ≤ m := by
        rw [← hm] at hp
        exact_mod_cast hp
      have : NeZero m := ⟨by omega⟩
      exact (onsetS_le P ((hSN m).2 hm.ge)).trans hm.le
  · rcases eq_or_ne q ⊤ with htop | hne
    · rw [htop]
      exact le_top
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
      have hm1 : 1 ≤ m := by
        have h := hp.trans hpq
        rw [← hm] at h
        exact_mod_cast h
      exact (onsetT_le P hm1 ((hTN m hm1).2 hm.ge)).trans hm.le

end MPC
