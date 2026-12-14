module

public import LeanMPCTheorems.Ladder.Profiles

/-!
# Theorem 1(d) and (e): onsets; two states suffice, one does not

* Theorem 1(d): `MPC.onsetS_le_onsetT`, `MPC.onsetS_eq_one_iff`, `MPC.shiftProp_iff_onsetS_le`,
  `MPC.wtc_iff_onsetT_le`, `MPC.Digraph.wtc_iff_terminalLaw`;
* Theorem 1(e): `MPC.E1.trueRungs`, `MPC.E1.onsets`, `MPC.E1.no_terminalLaw`,
  `MPC.E1.feasibleSets`, `MPC.onsetS_of_unique`.

The realisation of the onsets in Theorem 1(d), `MPC.onset_pair_realised`, is proved in
`LeanMPCTheorems/Ladder/Realisation.lean`.

Tools for finite digraph problems: on a feasibility-only problem, `Λ(a,b)` says that every
`s ∈ R_b` with `s ∈ X_a` lies in `X_{a+1}` (`MPC.Problem.rung_iff_of_isFeasibilityOnly`); for a
finite digraph the sets `X_N` and `R_b` follow a computable `Finset` recursion
(`MPC.Digraph.feasible_succ_eq`, `MPC.Digraph.reach_succ_eq`), so finitely many checks can be done
by `decide`.
-/

@[expose] public section

namespace MPC

namespace Problem

variable {X U : Type*} (P : Problem X U)

/-! ### Feasible sets, and rungs of feasibility-only problems -/

theorem mem_feasible_zero {x : X} : x ∈ P.feasible 0 ↔ x ∈ P.Xf := by
  rw [mem_feasible_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩

theorem mem_feasible_succ_iff {N : ℕ} {x : X} :
    x ∈ P.feasible (N + 1) ↔ ∃ u, (x, u) ∈ P.Z ∧ P.f x u ∈ P.feasible N := by
  simp only [mem_feasible_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w 0, hw.1, Fin.tail w, hw.2⟩
  · rintro ⟨u, hu, w, hw⟩
    exact ⟨Fin.cons u w, P.cons_mem_admSet_iff.2 ⟨hu, hw⟩⟩

theorem cost_eq_zero_of_isFeasibilityOnly (h : P.IsFeasibilityOnly) (N : ℕ) (x : X)
    (u : Fin N → U) : P.cost N x u = 0 := by
  induction N generalizing x with
  | zero => exact h.2 x
  | succ N ih =>
    rw [cost_succ, ih, h.1, add_zero]

theorem value_eq_zero_of_isFeasibilityOnly (h : P.IsFeasibilityOnly) {N : ℕ} {x : X}
    (hx : x ∈ P.feasible N) : P.value N x = 0 := by
  obtain ⟨u, hu⟩ := (P.mem_feasible_iff).1 hx
  refine le_antisymm ((P.value_le_cost hu).trans_eq ?_) (P.le_value_iff.2 fun v _ => ?_)
  · rw [P.cost_eq_zero_of_isFeasibilityOnly h]
    rfl
  · rw [P.cost_eq_zero_of_isFeasibilityOnly h]
    rfl

/-- On a feasibility-only problem, `Λ(a,b)` holds iff every `s ∈ R_b` with `s ∈ X_a` lies in
`X_{a+1}`. -/
theorem rung_iff_of_isFeasibilityOnly (h : P.IsFeasibilityOnly) (a b : ℕ) :
    P.Rung a b ↔ ∀ s ∈ P.reach b, s ∈ P.feasible a → s ∈ P.feasible (a + 1) := by
  refine forall₂_congr fun s _ => ⟨fun hle hs => ?_, fun himp => ?_⟩
  · by_contra hns
    rw [P.value_eq_zero_of_isFeasibilityOnly h hs, (P.value_eq_top_iff).2 hns] at hle
    exact absurd hle (not_le.2 (EReal.coe_lt_top 0))
  · by_cases hs : s ∈ P.feasible a
    · rw [P.value_eq_zero_of_isFeasibilityOnly h (himp hs),
        P.value_eq_zero_of_isFeasibilityOnly h hs]
    · rw [(P.value_eq_top_iff).2 hs]
      exact le_top

end Problem

/-! ### Onsets -/

section Onsets

variable {X U : Type*} (P : Problem X U)

theorem one_le_onsetS : 1 ≤ P.onsetS :=
  le_iInf fun N => le_iInf fun hN => le_iInf fun _ => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hN.out

theorem onsetS_le {N : ℕ} [NeZero N] (h : P.ShiftProp N) : P.onsetS ≤ N :=
  iInf_le_of_le N (iInf_le_of_le inferInstance (iInf_le_of_le h le_rfl))

theorem le_onsetS {n : ℕ∞} (h : ∀ (N : ℕ) [NeZero N], P.ShiftProp N → n ≤ N) : n ≤ P.onsetS :=
  le_iInf fun N => le_iInf fun hN => le_iInf fun hS => @h N hN hS

theorem one_le_onsetT : 1 ≤ P.onsetT :=
  le_iInf fun N => le_iInf fun hN => le_iInf fun _ => by exact_mod_cast hN

theorem onsetT_le {N : ℕ} (hN : 1 ≤ N) (h : P.WTC N) : P.onsetT ≤ N :=
  iInf_le_of_le N (iInf_le_of_le hN (iInf_le_of_le h le_rfl))

theorem le_onsetT {n : ℕ∞} (h : ∀ N : ℕ, 1 ≤ N → P.WTC N → n ≤ N) : n ≤ P.onsetT :=
  le_iInf fun N => le_iInf fun hN => le_iInf fun hW => h N hN hW

/-- `S_M ⇒ S_N` for `1 ≤ M ≤ N` (`𝒯` is an up-set). -/
theorem shiftProp_mono {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ≤ N) (h : P.ShiftProp M) :
    P.ShiftProp N := by
  have hM := NeZero.ne M
  refine (rung_iff_shiftProp P N).1 ((trueRungs_isUpSet P).2 _ ((rung_iff_shiftProp P M).2 h)
    (N - 1, N) (show N - 1 ≤ N by omega) ⟨show M - 1 ≤ N - 1 by omega, hMN⟩)

/-- `WTC_M ⇒ WTC_N` for `M ≤ N`. -/
theorem wtc_mono {M N : ℕ} (hMN : M ≤ N) (h : P.WTC M) : P.WTC N :=
  (rung_zero_iff_wtc P N).1 ((trueRungs_isUpSet P).2 _ ((rung_zero_iff_wtc P M).2 h)
    (0, N) (Nat.zero_le N) ⟨le_rfl, hMN⟩)

/-- `WTC_N ⇒ S_N` for `N ≥ 1`. -/
theorem shiftProp_of_wtc {N : ℕ} [NeZero N] (h : P.WTC N) : P.ShiftProp N :=
  (rung_iff_shiftProp P N).1 ((trueRungs_isUpSet P).2 _ ((rung_zero_iff_wtc P N).2 h)
    (N - 1, N) (show N - 1 ≤ N by omega) ⟨Nat.zero_le _, le_rfl⟩)

/-- Theorem 1(d): for `N ≥ 1`, `S_N ⇔ N_S ≤ N`. -/
theorem shiftProp_iff_onsetS_le (N : ℕ) [NeZero N] : P.ShiftProp N ↔ P.onsetS ≤ N := by
  refine ⟨onsetS_le P, fun h => ?_⟩
  by_contra hS
  have hle : ((N + 1 : ℕ) : ℕ∞) ≤ P.onsetS := le_onsetS P fun M _ hM => by
    refine Nat.cast_le.2 ?_
    by_contra hlt
    exact hS (shiftProp_mono P (by omega) hM)
  have h' := hle.trans h
  norm_cast at h'
  omega

/-- Theorem 1(d): for `N ≥ 1`, `WTC_N ⇔ N_T ≤ N`. -/
theorem wtc_iff_onsetT_le (N : ℕ) (hN : 1 ≤ N) : P.WTC N ↔ P.onsetT ≤ N := by
  refine ⟨onsetT_le P hN, fun h => ?_⟩
  by_contra hW
  have hle : ((N + 1 : ℕ) : ℕ∞) ≤ P.onsetT := le_onsetT P fun M _ hM => by
    refine Nat.cast_le.2 ?_
    by_contra hlt
    exact hW (wtc_mono P (by omega) hM)
  have h' := hle.trans h
  norm_cast at h'
  omega

/-- Theorem 1(d): `N_S ≤ N_T`. -/
theorem onsetS_le_onsetT : P.onsetS ≤ P.onsetT :=
  le_onsetT P fun N hN hW => by
    have : NeZero N := ⟨by omega⟩
    exact onsetS_le P (shiftProp_of_wtc P hW)

/-- Theorem 1(d): `N_S = 1 ⇔ N_T = 1`. -/
theorem onsetS_eq_one_iff : P.onsetS = 1 ↔ P.onsetT = 1 := by
  have hS : P.onsetS = 1 ↔ P.ShiftProp 1 := by
    rw [shiftProp_iff_onsetS_le P 1, Nat.cast_one]
    exact ⟨fun h => h.le, fun h => le_antisymm h (one_le_onsetS P)⟩
  have hT : P.onsetT = 1 ↔ P.WTC 1 := by
    rw [wtc_iff_onsetT_le P 1 le_rfl, Nat.cast_one]
    exact ⟨fun h => h.le, fun h => le_antisymm h (one_le_onsetT P)⟩
  rw [hS, hT]
  exact (rung_iff_shiftProp P 1).symm.trans (rung_zero_iff_wtc P 1)

/-- `N_S = k` from `S_k` and `¬S_N` for `1 ≤ N < k`. -/
theorem onsetS_eq_of {k : ℕ} [NeZero k] (hk : P.ShiftProp k)
    (hlt : ∀ (N : ℕ) [NeZero N], N < k → ¬ P.ShiftProp N) : P.onsetS = k :=
  le_antisymm (onsetS_le P hk) (le_onsetS P fun N _ hN => Nat.cast_le.2 (by
    by_contra h
    exact hlt N (by omega) hN))

theorem onsetS_eq_top_of (h : ∀ (N : ℕ) [NeZero N], ¬ P.ShiftProp N) : P.onsetS = ⊤ :=
  eq_top_iff.2 (le_onsetS P fun N _ hN => absurd hN (h N))

/-- `N_T = k` from `WTC_k` and `¬WTC_N` for `1 ≤ N < k`. -/
theorem onsetT_eq_of {k : ℕ} (hk1 : 1 ≤ k) (hk : P.WTC k)
    (hlt : ∀ N : ℕ, 1 ≤ N → N < k → ¬ P.WTC N) : P.onsetT = k :=
  le_antisymm (onsetT_le P hk1 hk) (le_onsetT P fun N hN hW => Nat.cast_le.2 (by
    by_contra h
    exact hlt N hN (by omega) hW))

theorem onsetT_eq_top_of (h : ∀ N : ℕ, 1 ≤ N → ¬ P.WTC N) : P.onsetT = ⊤ :=
  eq_top_iff.2 (le_onsetT P fun N hN hW => absurd hW (h N hN))

/-- If `𝒯(P) = ↑(0,k)` with `k ≥ 1`, then `N_S = N_T = k`. -/
theorem onsets_of_trueRungs_eq_principal {k : ℕ} (hk : 1 ≤ k)
    (h : P.trueRungs = principalUpSet (0, k)) : P.onsetS = k ∧ P.onsetT = k := by
  have hS : ∀ (N : ℕ) [NeZero N], P.ShiftProp N ↔ k ≤ N := fun N _ => by
    rw [← rung_iff_shiftProp, h]
    exact ⟨fun hm => hm.2.2, fun hkN => ⟨show N - 1 ≤ N by omega, Nat.zero_le _, hkN⟩⟩
  have hW : ∀ N : ℕ, P.WTC N ↔ k ≤ N := fun N => by
    rw [← rung_zero_iff_wtc, h]
    exact ⟨fun hm => hm.2.2, fun hkN => ⟨Nat.zero_le _, le_rfl, hkN⟩⟩
  have : NeZero k := ⟨by omega⟩
  exact ⟨onsetS_eq_of P ((hS k).2 le_rfl) fun N _ hN h' => absurd ((hS N).1 h') (by omega),
    onsetT_eq_of P hk ((hW k).2 le_rfl) fun N _ hN h' => absurd ((hW N).1 h') (by omega)⟩

end Onsets

/-! ### Digraph problems -/

namespace Digraph

variable {V : Type*} [Fintype V] (E : V → V → Prop) (T : Set V)

theorem mem_feasible_succ_iff {N : ℕ} {x : V} :
    x ∈ (problem V E T).feasible (N + 1) ↔ ∃ u, E x u ∧ u ∈ (problem V E T).feasible N :=
  Problem.mem_feasible_succ_iff _

theorem feasible_zero : (problem V E T).feasible 0 = T :=
  Set.ext fun _ => Problem.mem_feasible_zero _

theorem mem_reach_succ_iff {b : ℕ} {y : V} :
    y ∈ (problem V E T).reach (b + 1) ↔ ∃ x ∈ (problem V E T).reach b, E x y :=
  ⟨fun ⟨x, hx, _, hu, h⟩ => ⟨x, hx, h ▸ hu⟩, fun ⟨x, hx, hE⟩ => ⟨x, hx, y, hE, rfl⟩⟩

/-- On a digraph problem, `Λ(a,b)` holds iff `R_b ∩ X_a ⊆ X_{a+1}`. -/
theorem rung_iff (a b : ℕ) :
    (problem V E T).Rung a b ↔ ∀ s ∈ (problem V E T).reach b,
      s ∈ (problem V E T).feasible a → s ∈ (problem V E T).feasible (a + 1) :=
  Problem.rung_iff_of_isFeasibilityOnly _ (problem_isFeasibilityOnly E T) a b

/-- Theorem 1(d): for finite digraph problems and `N ∈ ℕ`, `WTC_N` holds iff some `κ_f`
satisfies (3)–(5) on `X_f ∩ R_N`. -/
theorem wtc_iff_terminalLaw (N : ℕ) :
    (problem V E T).WTC N ↔
      ∃ κf : V → V, (problem V E T).TerminalLaw κf ((problem V E T).Xf ∩ (problem V E T).reach N) :=
  ⟨fun h => terminalLaw_of_wtc_of_attained _ N ⟨id⟩ h (attained_of_wtc_of_finite _ N h),
    wtc_of_terminalLaw _ N⟩

section Finset

variable [DecidableEq V] [DecidableRel E]

/-- One step of the feasible sets of a finite digraph: `X_{N+1} = { x : ∃ u, E x u ∧ u ∈ X_N }`. -/
def stepF (F : Finset V) : Finset V :=
  Finset.univ.filter fun x => ∃ u, E x u ∧ u ∈ F

/-- One step of the reach sets of a finite digraph: `R_{b+1} = { y : ∃ x ∈ R_b, E x y }`. -/
def stepR (F : Finset V) : Finset V :=
  Finset.univ.filter fun y => ∃ x, x ∈ F ∧ E x y

theorem feasible_succ_eq {N : ℕ} {F : Finset V} (h : (problem V E T).feasible N = ↑F) :
    (problem V E T).feasible (N + 1) = ↑(stepF E F) := by
  ext x
  rw [mem_feasible_succ_iff, h]
  simp [stepF]

omit [DecidableEq V] [DecidableRel E] in
theorem reach_zero_eq : (problem V E T).reach 0 = ↑(Finset.univ : Finset V) := by
  simp

omit [DecidableEq V] in
theorem reach_succ_eq {b : ℕ} {F : Finset V} (h : (problem V E T).reach b = ↑F) :
    (problem V E T).reach (b + 1) = ↑(stepR E F) := by
  ext y
  rw [mem_reach_succ_iff, h]
  simp [stepR]

theorem feasible_stable {k : ℕ} {F : Finset V} (h : (problem V E T).feasible k = ↑F)
    (hF : stepF E F = F) : ∀ N, k ≤ N → (problem V E T).feasible N = ↑F := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => exact h
  | succ n _ ih => rw [feasible_succ_eq E T ih, hF]

omit [DecidableEq V] in
theorem reach_stable {k : ℕ} {F : Finset V} (h : (problem V E T).reach k = ↑F)
    (hF : stepR E F = F) : ∀ b, k ≤ b → (problem V E T).reach b = ↑F := by
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => exact h
  | succ n _ ih => rw [reach_succ_eq E T ih, hF]

omit [DecidableEq V] [DecidableRel E] in
/-- A rung of a finite digraph, decided from the `Finset`s of `R_b`, `X_a` and `X_{a+1}`. -/
theorem rung_iff_finset {a b : ℕ} {FR F1 F2 : Finset V} (hR : (problem V E T).reach b = ↑FR)
    (h1 : (problem V E T).feasible a = ↑F1) (h2 : (problem V E T).feasible (a + 1) = ↑F2) :
    (problem V E T).Rung a b ↔ ∀ s ∈ FR, s ∈ F1 → s ∈ F2 := by
  rw [rung_iff, hR, h1, h2]
  simp only [Finset.mem_coe]

/-- The iterated feasible `Finset`s `stepF^n F₀` (equal to `X_n` when `X_0 = F₀`). -/
def iterF (F₀ : Finset V) (n : ℕ) : Finset V :=
  (stepF E)^[n] F₀

/-- The iterated reach `Finset`s `stepR^n univ` (equal to `R_n`). -/
def iterR (n : ℕ) : Finset V :=
  (stepR E)^[n] Finset.univ

theorem feasible_eq_iterF {F₀ : Finset V} (h0 : (problem V E T).feasible 0 = ↑F₀) (n : ℕ) :
    (problem V E T).feasible n = ↑(iterF E F₀ n) := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [feasible_succ_eq E T ih, iterF, iterF, Function.iterate_succ_apply']

omit [DecidableEq V] in
theorem reach_eq_iterR (n : ℕ) : (problem V E T).reach n = ↑(iterR E n) := by
  induction n with
  | zero => exact reach_zero_eq E T
  | succ n ih => rw [reach_succ_eq E T ih, iterR, iterR, Function.iterate_succ_apply']

omit [Fintype V] [DecidableEq V] [DecidableRel E] in
theorem iterate_stable {α : Type*} (g : α → α) (x : α) {K : ℕ} (hK : g (g^[K] x) = g^[K] x) :
    ∀ n, K ≤ n → g^[n] x = g^[K] x := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [Function.iterate_succ_apply', ih, hK]

omit [Fintype V] [DecidableEq V] [DecidableRel E] in
theorem iterate_min {α : Type*} (g : α → α) (x : α) {K : ℕ} (hK : g (g^[K] x) = g^[K] x)
    (n : ℕ) : g^[n] x = g^[min n K] x := by
  rcases le_total n K with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, iterate_stable g x hK n h]

omit [Fintype V] [DecidableEq V] [DecidableRel E] in
theorem iterate_min_succ {α : Type*} (g : α → α) (x : α) {K : ℕ} (hK : g (g^[K] x) = g^[K] x)
    (n : ℕ) : g^[n + 1] x = g^[min n K + 1] x := by
  rcases le_total n K with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, iterate_stable g x hK (n + 1) (by omega),
      Function.iterate_succ_apply', hK]

/-- For a finite digraph whose feasible and reach `Finset`s are stationary from `K` on, the rungs
are `Λ(a,b) ⇔ k ≤ a + b` as soon as this holds for `a, b ≤ K` (a finite check, by `decide`). -/
theorem rung_iff_le_add {F₀ : Finset V} (h0 : (problem V E T).feasible 0 = ↑F₀) {K k : ℕ}
    (hkK : k ≤ K) (hF : stepF E (iterF E F₀ K) = iterF E F₀ K)
    (hR : stepR E (iterR E K) = iterR E K)
    (hdec : ∀ a < K + 1, ∀ b < K + 1,
      ((∀ s ∈ iterR E b, s ∈ iterF E F₀ a → s ∈ iterF E F₀ (a + 1)) ↔ k ≤ a + b))
    (a b : ℕ) : (problem V E T).Rung a b ↔ k ≤ a + b := by
  rw [rung_iff_finset E T (reach_eq_iterR E T b) (feasible_eq_iterF E T h0 a)
    (feasible_eq_iterF E T h0 (a + 1)), iterR, iterF, iterF, iterate_min _ _ hR b,
    iterate_min _ _ hF a, iterate_min_succ _ _ hF a]
  exact (hdec (min a K) (by omega) (min b K) (by omega)).trans (by omega)

end Finset

end Digraph

/-- If `Λ(a,b) ⇔ k ≤ a + b` for all `a, b`, then `𝒯 = ↑(0,k)`. -/
theorem trueRungs_eq_principal_of {X U : Type*} (P : Problem X U) {k : ℕ}
    (h : ∀ a b, P.Rung a b ↔ k ≤ a + b) : P.trueRungs = principalUpSet (0, k) := by
  ext ⟨a, N⟩
  rw [Problem.mem_trueRungs, h]
  show a ≤ N ∧ k ≤ a + (N - a) ↔ a ≤ N ∧ (0 ≤ a ∧ k ≤ N)
  omega

/-! ### Theorem 1(e) -/

namespace E1

/-- The two states `c` and `z` of `E1`. -/
inductive State
  | c | z
  deriving DecidableEq

open State

instance : Fintype State :=
  ⟨{c, z}, fun x => by cases x <;> simp⟩

/-- The edges `E = {(c,c), (c,z), (z,c)}` of `E1`. -/
def edges : Finset (State × State) :=
  {(c, c), (c, z), (z, c)}

/-- The relation `E` of `E1`. -/
def E (x y : State) : Prop :=
  (x, y) ∈ edges

instance : DecidableRel E := fun x y => inferInstanceAs (Decidable ((x, y) ∈ edges))

/-- Theorem 1(e): `E1 = P({c,z}, E, {z})`. -/
abbrev problem : Problem State State :=
  Digraph.problem State E {z}

theorem feasible_zero : problem.feasible 0 = ↑({z} : Finset State) := by
  rw [Digraph.feasible_zero, Finset.coe_singleton]

theorem feasible_one : problem.feasible 1 = ↑({c} : Finset State) := by
  rw [Digraph.feasible_succ_eq E {z} feasible_zero, show Digraph.stepF E {z} = {c} by decide]

theorem feasible_ge_two : ∀ N, 2 ≤ N → problem.feasible N = ↑(Finset.univ : Finset State) := by
  have h2 : problem.feasible 2 = ↑(Finset.univ : Finset State) := by
    rw [Digraph.feasible_succ_eq E {z} feasible_one,
      show Digraph.stepF E {c} = Finset.univ by decide]
  exact Digraph.feasible_stable E {z} h2 (by decide)

theorem reach_eq : ∀ b, problem.reach b = ↑(Finset.univ : Finset State) :=
  fun b => Digraph.reach_stable E {z} (Digraph.reach_zero_eq E {z}) (by decide) b (Nat.zero_le b)

theorem rung_iff (a b : ℕ) : problem.Rung a b ↔ 1 ≤ a := by
  rw [Digraph.rung_iff, reach_eq]
  constructor
  · intro h
    by_contra ha
    have ha0 : a = 0 := by omega
    subst ha0
    have hz := h z (Finset.mem_coe.2 (Finset.mem_univ z)) (by rw [feasible_zero]; simp)
    rw [feasible_one] at hz
    simp at hz
  · intro ha s _ _
    rw [feasible_ge_two (a + 1) (by omega)]
    exact Finset.mem_coe.2 (Finset.mem_univ s)

/-- Theorem 1(e): `𝒯(E1) = { (a,N) ∈ Ω : a ≥ 1 }`. -/
theorem trueRungs : problem.trueRungs = {p | p ∈ Omega ∧ 1 ≤ p.1} := by
  ext ⟨a, N⟩
  exact and_congr Iff.rfl (rung_iff a (N - a))

/-- Theorem 1(e): `N_S(E1) = 2` and `N_T(E1) = ∞`. -/
theorem onsets : problem.onsetS = 2 ∧ problem.onsetT = ⊤ := by
  have hS : ∀ (N : ℕ) [NeZero N], problem.ShiftProp N ↔ 2 ≤ N := fun N _ => by
    rw [← rung_iff_shiftProp, Problem.mem_trueRungs, rung_iff]
    have := NeZero.ne N
    constructor
    · intro h
      simp only at h
      omega
    · intro h
      exact ⟨show N - 1 ≤ N by omega, show 1 ≤ N - 1 by omega⟩
  refine ⟨onsetS_eq_of problem ((hS 2).2 le_rfl) fun N _ hN h => Nat.not_le.2 hN ((hS N).1 h),
    onsetT_eq_top_of problem fun N _ h => ?_⟩
  have h' := (rung_zero_iff_wtc problem N).2 h
  rw [Problem.mem_trueRungs, rung_iff] at h'
  exact absurd h'.2 (by simp)

/-- Theorem 1(e): for every `N ≥ 1`, `z ∈ X_f ∩ R_N`, and no `κ_f` satisfies (3) and (4)
at `z`. -/
theorem no_terminalLaw :
    ∀ N : ℕ, 1 ≤ N → z ∈ problem.Xf ∩ problem.reach N ∧
      ¬ ∃ κf : State → State, (z, κf z) ∈ problem.Z ∧ problem.f z (κf z) ∈ problem.Xf := by
  intro N _
  refine ⟨⟨rfl, by rw [reach_eq]; exact Finset.mem_coe.2 (Finset.mem_univ z)⟩, ?_⟩
  rintro ⟨κf, h4, h5⟩
  have h5' : κf z = z := h5
  have h4' : E z (κf z) := h4
  rw [h5'] at h4'
  exact absurd h4' (by decide)

/-- Theorem 1(e): `X_1 = {c}`; the one-step plan `(z)` lies in `A_1(c)`; `z ∉ X_1`; and
`X_N = {c,z}` for every `N ≥ 2`. -/
theorem feasibleSets :
    problem.feasible 1 = {c} ∧ ![z] ∈ problem.admSet 1 c ∧ z ∉ problem.feasible 1 ∧
      ∀ N : ℕ, 2 ≤ N → problem.feasible N = {c, z} := by
  refine ⟨by rw [feasible_one, Finset.coe_singleton], ⟨show E c z by decide, rfl⟩, ?_, fun N hN => ?_⟩
  · rw [feasible_one]
    simp
  · rw [feasible_ge_two N hN]
    ext s
    cases s <;> simp

end E1

/-- "`X` has exactly one element", as used in Theorem 1(e), is `Nonempty (Unique X)`. -/
theorem exists_forall_eq_iff_nonempty_unique {X : Type*} :
    (∃ x₀ : X, ∀ x : X, x = x₀) ↔ Nonempty (Unique X) :=
  ⟨fun ⟨x₀, h⟩ => ⟨⟨⟨x₀⟩, h⟩⟩, fun ⟨u⟩ => ⟨default, u.uniq⟩⟩

/-- Theorem 1(e): every problem whose state type has exactly one element has
`N_S ∈ {1, ∞}`. -/
theorem onsetS_of_unique {X U : Type*} (P : Problem X U) (hX : ∃ x₀ : X, ∀ x : X, x = x₀) :
    P.onsetS = 1 ∨ P.onsetS = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hX
  by_cases h1 : P.ShiftProp 1
  · left
    have h := (shiftProp_iff_onsetS_le P 1).1 h1
    rw [Nat.cast_one] at h
    exact le_antisymm h (one_le_onsetS P)
  · right
    have hf : ∀ x u, P.f x u = x₀ := fun _ _ => hx₀ _
    obtain ⟨s, hs, hlt⟩ : ∃ s ∈ P.reach 1, P.value 0 s < P.value 1 s := by
      by_contra hcon
      exact h1 ((rung_one_iff_shiftProp P 0).1 fun s hs =>
        not_lt.1 fun hlt => hcon ⟨s, hs, hlt⟩)
    obtain ⟨y, -, u₀, hu₀, -⟩ := hs
    rw [hx₀ y] at hu₀
    rw [hx₀ s] at hlt
    have hR1 : x₀ ∈ P.reach 1 := ⟨x₀, Set.mem_univ x₀, u₀, hu₀, hf x₀ u₀⟩
    have hup : ∀ a, P.value (a + 1) x₀ ≤ (P.ℓ x₀ u₀ : EReal) + P.value a x₀ := fun a => by
      rw [P.value_succ a x₀]
      refine (iInf₂_le u₀ hu₀).trans ?_
      rw [hf x₀ u₀]
    have hXf : x₀ ∈ P.Xf := by
      by_contra hX
      rw [P.value_zero_of_notMem hX] at hlt
      exact not_top_lt hlt
    rw [P.value_zero_of_mem hXf] at hlt
    have hV1_top : P.value 1 x₀ ≠ ⊤ :=
      ((hup 0).trans_lt (by rw [P.value_zero_of_mem hXf, ← EReal.coe_add]; exact EReal.coe_lt_top _)).ne
    have hV1_bot : P.value 1 x₀ ≠ ⊥ := ne_bot_of_gt hlt
    set v₁ := (P.value 1 x₀).toReal with hv₁
    have hV1 : P.value 1 x₀ = (v₁ : EReal) := (EReal.coe_toReal hV1_top hV1_bot).symm
    rw [hV1] at hlt
    have hv : P.Vf x₀ < v₁ := EReal.coe_lt_coe_iff.1 hlt
    have hd : ∀ u, (x₀, u) ∈ P.Z → v₁ - P.Vf x₀ ≤ P.ℓ x₀ u := fun u hu => by
      have h := P.value_succ 0 x₀
      have hle : P.value 1 x₀ ≤ (P.ℓ x₀ u : EReal) + P.value 0 (P.f x₀ u) := by
        rw [h]
        exact iInf₂_le u hu
      rw [hf x₀ u, P.value_zero_of_mem hXf, hV1, ← EReal.coe_add] at hle
      have := EReal.coe_le_coe_iff.1 hle
      linarith
    have hlow : ∀ a, ((v₁ - P.Vf x₀ : ℝ) : EReal) + P.value a x₀ ≤ P.value (a + 1) x₀ :=
      fun a => by
        rw [P.value_succ a x₀]
        refine le_iInf₂ fun u hu => ?_
        rw [hf x₀ u]
        exact add_le_add (EReal.coe_le_coe_iff.2 (hd u hu)) le_rfl
    have hreal : ∀ a, ∃ r : ℝ, P.value a x₀ = r := by
      intro a
      induction a with
      | zero => exact ⟨P.Vf x₀, P.value_zero_of_mem hXf⟩
      | succ a ih =>
        obtain ⟨r, hr⟩ := ih
        have lo := hlow a
        have hi := hup a
        rw [hr, ← EReal.coe_add] at lo hi
        exact ⟨_, (EReal.coe_toReal (hi.trans_lt (EReal.coe_lt_top _)).ne
          (ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) lo))).symm⟩
    refine onsetS_eq_top_of P fun N _ hN => ?_
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
    have hR := (rung_one_iff_shiftProp P a).2 hN x₀ hR1
    obtain ⟨r, hr⟩ := hreal a
    have lo := hlow a
    rw [hr, ← EReal.coe_add] at lo
    rw [hr] at hR
    have := EReal.coe_le_coe_iff.1 (lo.trans hR)
    linarith

end MPC
