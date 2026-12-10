module

public import LeanMPCTheorems.Ladder.Onsets

/-!
# Finite robust feasibility systems (D5.1); Theorems 5.1, 5.3 and 5.4a

* D5.1: `MPC.FinRobust` (successor sets, terminal set), `cpre` (`CPre`), `feas` (`X_N`), `RSF`
  (`RSF_N`, `N ≥ 1` as `[NeZero N]`), `onset` (`N^r_S`); nominal systems: `IsNominal`, `R`, `Y`
  (`Y_N = X_N ∩ R`) and `preR` (`Pre_R`).
* Theorem 5.1: `FinRobust.rsf_succ`, `FinRobust.rsf_iff_eventuallyConst`,
  `FinRobust.onset_le_two_pow`.
* Theorem 5.3: `FinRobust.cpre_iff_monotone`.
* Theorem 5.4a: `FinRobust.decision_criterion`.

Each input is identified with its successor set: `succ x` is the finite set of the sets `Succ(x,u)`.
-/

@[expose] public section

namespace MPC

/-- D5.1 (finite robust feasibility system): for every state `x`, the successor sets
`Succ(x,u)` (one per input `u`), all nonempty; and the terminal set `X_f`. -/
structure FinRobust (X : Type*) [Fintype X] [DecidableEq X] where
  /-- the successor sets `Succ(x,u)`, one per input `u` -/
  succ : X → Finset (Finset X)
  /-- every successor set is nonempty -/
  ne : ∀ x, ∀ S ∈ succ x, S.Nonempty
  /-- the terminal set `X_f` -/
  Xf : Finset X

/-! ### Iterates in a finite set -/

/-- Pigeonhole for an eventually constant orbit inside a finite set `T`: some `i < |T|` has
`g^[i] a = g^[i+1] a`. -/
theorem exists_iterate_eq_iterate_succ {α : Type*} (g : α → α) (a : α) (T : Finset α)
    (hT : ∀ N, g^[N] a ∈ T) (hev : ∃ K, ∀ N, K ≤ N → g^[N] a = g^[K] a) :
    ∃ i, i < T.card ∧ g^[i] a = g^[i + 1] a := by
  obtain ⟨K, hK⟩ := hev
  have key : ∀ i j, i < j → j ≤ T.card → g^[i] a = g^[j] a →
      ∃ i, i < T.card ∧ g^[i] a = g^[i + 1] a := by
    intro i j hij hj heq
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    have hd : 1 ≤ d := by omega
    have hper : ∀ s, g^[i + s] a = g^[i + d + s] a := fun s => by
      rw [add_comm i s, add_comm (i + d) s, Function.iterate_add_apply,
        Function.iterate_add_apply, heq]
    have hper' : ∀ p s, g^[i + s] a = g^[i + s + p * d] a := by
      intro p
      induction p with
      | zero => intro s; simp
      | succ p ih =>
        intro s
        have h1 := hper (s + p * d)
        have e1 : i + (s + p * d) = i + s + p * d := by ring
        have e2 : i + d + (s + p * d) = i + s + (p + 1) * d := by ring
        rw [e1, e2] at h1
        rw [ih s, h1]
    have hKd : K ≤ K * d := Nat.le_mul_of_pos_right K hd
    have h0 := hper' K 0
    have h1 := hper' K 1
    rw [add_zero] at h0
    refine ⟨i, by omega, ?_⟩
    rw [h0, h1, hK _ (le_add_left hKd), hK _ (le_add_left hKd)]
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (f := fun N => g^[N] a) (by simp)
    (fun N _ => Finset.mem_coe.2 (hT N))
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h (by omega) heq
  · exact key j i h (by omega) heq.symm

namespace FinRobust

variable {X : Type*} [Fintype X] [DecidableEq X] (P : FinRobust X)

/-- D5.1: `CPre(Y) = { x : ∃ S ∈ succ(x), S ⊆ Y }`. -/
def cpre (Y : Finset X) : Finset X :=
  Finset.univ.filter fun x => ∃ S ∈ P.succ x, S ⊆ Y

/-- D5.1: `X_0 = X_f` and `X_{N+1} = CPre(X_N)`. -/
def feas (N : ℕ) : Finset X :=
  P.cpre^[N] P.Xf

/-- D5.1: `RSF_N :⇔ ∀ x ∀ S ∈ succ(x), S ⊆ X_{N−1} ⇒ S ⊆ X_N` (`N ≥ 1` is `[NeZero N]`). -/
def RSF (N : ℕ) [NeZero N] : Prop :=
  ∀ x, ∀ S ∈ P.succ x, S ⊆ P.feas (N - 1) → S ⊆ P.feas N

/-- D5.1: `N^r_S = min { N ≥ 1 : RSF_N } ∈ ℕ∞`. -/
noncomputable def onset : ℕ∞ :=
  ⨅ (N : ℕ) (_ : NeZero N) (_ : P.RSF N), (N : ℕ∞)

/-- D5.1 (nominal system): every successor set is a singleton. -/
def IsNominal : Prop :=
  ∀ x, ∀ S ∈ P.succ x, ∃ y, S = {y}

/-- D5.1: `R = ⋃_x ⋃_{S ∈ succ(x)} S` (for nominal systems, `m = |R|`). -/
def R : Finset X :=
  Finset.univ.biUnion fun x => (P.succ x).biUnion id

/-- D5.1: `Y_N = X_N ∩ R`. -/
def Y (N : ℕ) : Finset X :=
  P.feas N ∩ P.R

/-- 5.4c: `Pre_R(Y) = { x ∈ R : ∃ {y} ∈ succ(x), y ∈ Y }`. -/
def preR (Z : Finset X) : Finset X :=
  P.R.filter fun x => ∃ y, {y} ∈ P.succ x ∧ y ∈ Z

/-! ### Basic API -/

theorem mem_cpre {Z : Finset X} {x : X} : x ∈ P.cpre Z ↔ ∃ S ∈ P.succ x, S ⊆ Z := by
  simp [cpre]

theorem feas_zero : P.feas 0 = P.Xf := rfl

theorem feas_succ (N : ℕ) : P.feas (N + 1) = P.cpre (P.feas N) :=
  Function.iterate_succ_apply' _ _ _

theorem cpre_mono : Monotone P.cpre := fun _ _ h _ hx => by
  obtain ⟨S, hS, hSY⟩ := P.mem_cpre.1 hx
  exact P.mem_cpre.2 ⟨S, hS, hSY.trans h⟩

theorem cpre_empty : P.cpre ∅ = ∅ := by
  ext x
  simp only [mem_cpre, Finset.subset_empty, Finset.notMem_empty, iff_false]
  rintro ⟨S, hS, rfl⟩
  exact Finset.not_nonempty_empty (P.ne x _ hS)

theorem mem_R {y : X} : y ∈ P.R ↔ ∃ x, ∃ S ∈ P.succ x, y ∈ S := by
  simp [R]

theorem onset_le {N : ℕ} [NeZero N] (h : P.RSF N) : P.onset ≤ N :=
  iInf_le_of_le N (iInf_le_of_le inferInstance (iInf_le_of_le h le_rfl))

theorem le_onset {n : ℕ∞} (h : ∀ (N : ℕ) [NeZero N], P.RSF N → n ≤ N) : n ≤ P.onset :=
  le_iInf fun N => le_iInf fun hN => le_iInf fun hS => @h N hN hS

/-- `X_{N−1} ⊆ X_N` implies `RSF_N`. -/
theorem rsf_of_subset {N : ℕ} [NeZero N] (h : P.feas (N - 1) ⊆ P.feas N) : P.RSF N :=
  fun _ _ _ hS => hS.trans h

/-- `RSF_N` implies `X_N ⊆ X_{N+1}`. -/
theorem feas_subset_succ_of_rsf {N : ℕ} [NeZero N] (h : P.RSF N) :
    P.feas N ⊆ P.feas (N + 1) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
  intro x hx
  rw [feas_succ] at hx ⊢
  obtain ⟨S, hS, hSY⟩ := P.mem_cpre.1 hx
  exact P.mem_cpre.2 ⟨S, hS, h x S hS (by simpa using hSY)⟩

theorem feas_subset_add {N : ℕ} (h : P.feas N ⊆ P.feas (N + 1)) (s : ℕ) :
    P.feas (N + s) ⊆ P.feas (N + s + 1) := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    rw [show N + (s + 1) = N + s + 1 by omega, feas_succ, feas_succ]
    exact P.cpre_mono ih

/-- If `X_K = X_{K+1}`, then `X_N = X_K` for every `N ≥ K`. -/
theorem feas_stable {K : ℕ} (h : P.feas K = P.feas (K + 1)) :
    ∀ N, K ≤ N → P.feas N = P.feas K :=
  Digraph.iterate_stable P.cpre P.Xf ((P.feas_succ K).symm.trans h.symm)

/-- `RSF_N` makes `(X_N)` eventually constant. -/
theorem eventuallyConst_of_rsf {N : ℕ} [NeZero N] (h : P.RSF N) :
    ∃ K, ∀ M, K ≤ M → P.feas M = P.feas K := by
  have hsub := P.feas_subset_add (P.feas_subset_succ_of_rsf h)
  have hex : ∃ s, P.feas (N + s) = P.feas (N + s + 1) := by
    by_contra hne
    simp only [not_exists] at hne
    have hcard : ∀ s, s ≤ (P.feas (N + s)).card := by
      intro s
      induction s with
      | zero => exact Nat.zero_le _
      | succ s ih =>
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub s, hne s⟩)
        rw [show N + (s + 1) = N + s + 1 by omega]
        omega
    have h1 := hcard (Fintype.card X + 1)
    have h2 := Finset.card_le_univ (P.feas (N + (Fintype.card X + 1)))
    omega
  obtain ⟨s, hs⟩ := hex
  exact ⟨N + s, P.feas_stable hs⟩

/-! ### Theorem 5.1 -/

/-- Theorem 5.1: `RSF_N ⇒ RSF_{N+1}`. -/
theorem rsf_succ (N : ℕ) [NeZero N] (h : P.RSF N) : P.RSF (N + 1) :=
  P.rsf_of_subset (by rw [Nat.add_sub_cancel]; exact P.feas_subset_succ_of_rsf h)

/-- Theorem 5.1: some `RSF_N` with `N ≥ 1` holds iff `(X_N)_N` is eventually constant. -/
theorem rsf_iff_eventuallyConst :
    (∃ (N : ℕ) (_ : NeZero N), P.RSF N) ↔ ∃ K, ∀ N, K ≤ N → P.feas N = P.feas K := by
  constructor
  · rintro ⟨N, _, h⟩
    exact P.eventuallyConst_of_rsf h
  · rintro ⟨K, hK⟩
    refine ⟨K + 1, inferInstance, P.rsf_of_subset ?_⟩
    rw [Nat.add_sub_cancel, hK (K + 1) (Nat.le_succ K)]

/-- If some `RSF_N` holds, some `i < 2^n` has `X_i = X_{i+1}`. -/
theorem exists_feas_eq_succ (h : ∃ (N : ℕ) (_ : NeZero N), P.RSF N) :
    ∃ i, i < 2 ^ Fintype.card X ∧ P.feas i = P.feas (i + 1) := by
  obtain ⟨i, hi, heq⟩ := exists_iterate_eq_iterate_succ P.cpre P.Xf Finset.univ
    (fun _ => Finset.mem_univ _) ((P.rsf_iff_eventuallyConst).1 h)
  rw [Finset.card_univ, Fintype.card_finset] at hi
  exact ⟨i, hi, heq⟩

/-- Theorem 5.1: if some `RSF_N` (`N ≥ 1`) holds, then `N^r_S ≤ 2^n` with `n = |X|`. -/
theorem onset_le_two_pow (h : ∃ (N : ℕ) (_ : NeZero N), P.RSF N) :
    P.onset ≤ 2 ^ Fintype.card X := by
  obtain ⟨i, hi, heq⟩ := P.exists_feas_eq_succ h
  have hR : P.RSF (i + 1) := P.rsf_of_subset (by rw [Nat.add_sub_cancel, heq])
  refine (P.onset_le hR).trans ?_
  exact_mod_cast hi

/-! ### Theorem 5.3 -/

/-- Theorem 5.3: a map `F : Finset X → Finset X` equals `CPre` of some finite robust feasibility
system on `X` iff `F` is monotone and `F(∅) = ∅`. -/
theorem cpre_iff_monotone (F : Finset X → Finset X) :
    (∃ P : FinRobust X, P.cpre = F) ↔ Monotone F ∧ F ∅ = ∅ := by
  constructor
  · rintro ⟨P, rfl⟩
    exact ⟨P.cpre_mono, P.cpre_empty⟩
  · rintro ⟨hmono, hempty⟩
    refine ⟨⟨fun x => Finset.univ.filter fun Z => x ∈ F Z ∧ Z.Nonempty,
      fun x S hS => (Finset.mem_filter.1 hS).2.2, ∅⟩, ?_⟩
    funext Z
    ext x
    rw [mem_cpre]
    constructor
    · rintro ⟨S, hS, hSZ⟩
      exact hmono hSZ (Finset.mem_filter.1 hS).2.1
    · intro hx
      rcases Z.eq_empty_or_nonempty with rfl | hne
      · rw [hempty] at hx
        exact absurd hx (Finset.notMem_empty x)
      · exact ⟨Z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx, hne⟩, subset_rfl⟩

/-! ### Theorem 5.4a -/

/-- Theorem 5.4a (bounded iteration): `(∃ N ≥ 1, RSF_N) ⇔ RSF_{2^n} ⇔ X_{2^n} = X_{2^n+1}`,
with `n = |X|`. -/
theorem decision_criterion :
    ((∃ (N : ℕ) (_ : NeZero N), P.RSF N) ↔ P.RSF (2 ^ Fintype.card X)) ∧
      (P.RSF (2 ^ Fintype.card X) ↔
        P.feas (2 ^ Fintype.card X) = P.feas (2 ^ Fintype.card X + 1)) := by
  have hA : (∃ (N : ℕ) (_ : NeZero N), P.RSF N) →
      P.RSF (2 ^ Fintype.card X) ∧
        P.feas (2 ^ Fintype.card X) = P.feas (2 ^ Fintype.card X + 1) := by
    intro h
    obtain ⟨i, hi, heq⟩ := P.exists_feas_eq_succ h
    have hst := P.feas_stable heq
    refine ⟨P.rsf_of_subset ?_, ?_⟩
    · rw [hst (2 ^ Fintype.card X - 1) (by omega), hst (2 ^ Fintype.card X) (by omega)]
    · rw [hst (2 ^ Fintype.card X) (by omega), hst (2 ^ Fintype.card X + 1) (by omega)]
  have hB : P.RSF (2 ^ Fintype.card X) → ∃ (N : ℕ) (_ : NeZero N), P.RSF N :=
    fun h => ⟨_, inferInstance, h⟩
  have hC : P.feas (2 ^ Fintype.card X) = P.feas (2 ^ Fintype.card X + 1) →
      ∃ (N : ℕ) (_ : NeZero N), P.RSF N :=
    fun h => (P.rsf_iff_eventuallyConst).2 ⟨_, P.feas_stable h⟩
  exact ⟨⟨fun h => (hA h).1, hB⟩, ⟨fun h => (hA (hB h)).2, fun h => (hA (hC h)).1⟩⟩

end FinRobust

end MPC
