module

public import LeanMPCTheorems.Terminal.Reached
public import LeanMPCTheorems.Ladder.Onsets

/-!
# Reached terminal states at every horizon `N`: `WTC_N(S)` and `W*_N`

The weak condition and the largest weak terminal set of `Terminal/Reached.lean` at a general
horizon `N`, with `WTC_N` of Definition 1. For `N = 1` they are those of `Terminal/Reached.lean`
(`MPC.wtcSetN_one`, `MPC.wStarN_one`).

* `MPC.Problem.WTCSetN N S` is `WTC_N(S) :⇔ ∀ y ∈ S ∩ R_N, inf Γ_S(y) ≤ V_f(y)`;
  `MPC.Problem.wtcFamilyN N` is `𝒲_N = { S : WTC_N(S) }` and `MPC.Problem.wStarN N` is
  `W*_N = ⋃ 𝒲_N`.
* `MPC.wtcSetN_iff_wtc`: `WTC_N(S)` is `WTC_N` of `P[S]`.
* `MPC.cl_imp_wtcN`, `MPC.wtcN_iff_inter_reachN`,
  `MPC.wtcN_iff_cl_inter_reachN`.
* `MPC.wtcFamilyN_sUnion`, `MPC.cStar_subset_wStarN`,
  `MPC.largest_terminal_monoN`; moreover `MPC.wtcSetN_mono` and `MPC.wStarN_mono`
  (`W* = W*_1 ⊆ W*_2 ⊆ ⋯`).
* `MPC.noGainN_of_attained` (`W*_N ∩ R_N = C* ∩ R_N`, and `P[W*_N]`,
  `P[C*]` agree at every horizon `M ≥ N`).
* `MPC.gapExampleN`: the gap example at every horizon.
* `MPC.shiftProp_of_wtcSetN`: `WTC_N(S)` gives the shift property of `P[S]` at every horizon
  `M ≥ N`, `M ≥ 1`.
-/

@[expose] public section

namespace MPC

namespace Problem

variable {X U : Type*} (P : Problem X U)

/-- `WTC_N(S) :⇔ ∀ y ∈ S ∩ R_N, inf Γ_S(y) ≤ V_f(y)` (infimum in `EReal`). -/
def WTCSetN (N : ℕ) (S : Set X) : Prop :=
  ∀ y ∈ S ∩ P.reach N, ⨅ c ∈ P.Gamma S y, (c : EReal) ≤ P.Vf y

/-- `𝒲_N = { S : WTC_N(S) }`. -/
def wtcFamilyN (N : ℕ) : Set (Set X) :=
  {S | P.WTCSetN N S}

/-- `W*_N = ⋃ 𝒲_N`, the union of all `S` with `WTC_N(S)`. -/
def wStarN (N : ℕ) : Set X :=
  ⋃₀ P.wtcFamilyN N

/-- Successors of states in `R_N` lie in `R_{N+1} ⊆ R_N`, so `Γ_{S ∩ R_N}(y) = Γ_S(y)` for
`y ∈ R_N`. -/
theorem gamma_inter_reachN (S : Set X) {N : ℕ} {y : X} (hy : y ∈ P.reach N) :
    P.Gamma (S ∩ P.reach N) y = P.Gamma S y := by
  ext c
  constructor
  · rintro ⟨v, hvZ, hvS, rfl⟩
    exact ⟨v, hvZ, hvS.1, rfl⟩
  · rintro ⟨v, hvZ, hvS, rfl⟩
    exact ⟨v, hvZ, ⟨hvS, P.reach_succ_subset N ⟨y, hy, v, hvZ, rfl⟩⟩, rfl⟩

end Problem

variable {X U : Type*} (P : Problem X U)

/-- `WTC_N(S)` is the condition `WTC_N` of Definition 1 for the problem `P[S]`. -/
theorem wtcSetN_iff_wtc (N : ℕ) (S : Set X) :
    P.WTCSetN N S ↔ (P.withTerminal S).WTC N := by
  constructor
  · intro h y hy δ hδ
    have hyR : y ∈ P.reach N := by
      have h2 := hy.2
      rw [P.reach_withTerminal] at h2
      exact h2
    obtain ⟨c, ⟨v, hvZ, hvS, rfl⟩, hc⟩ :=
      (biInf_le_coe_iff (P.Gamma S y) (fun c => c) (P.Vf y)).1 (h y ⟨hy.1, hyR⟩) δ hδ
    exact ⟨v, hvZ, hvS, hc⟩
  · intro h y hy
    have hy' : y ∈ (P.withTerminal S).Xf ∩ (P.withTerminal S).reach N := by
      refine ⟨hy.1, ?_⟩
      rw [P.reach_withTerminal]
      exact hy.2
    refine (biInf_le_coe_iff (P.Gamma S y) (fun c => c) (P.Vf y)).2 fun δ hδ => ?_
    obtain ⟨v, hvZ, hvS, hle⟩ := h y hy' δ hδ
    exact ⟨P.ℓ y v + P.Vf (P.f y v), ⟨v, hvZ, hvS, rfl⟩, hle⟩

/-- For `N = 1`, `WTC_N(S)` is the weak condition `WTC(S)` of `Terminal/Reached.lean`. -/
theorem wtcSetN_one (S : Set X) : P.WTCSetN 1 S ↔ P.WTCSet S :=
  Iff.rfl

/-- For `N = 1`, `W*_N` is `W*` of `Terminal/Reached.lean`. -/
theorem wStarN_one : P.wStarN 1 = P.wStar :=
  rfl

/-- `CL(S) ⇒ WTC_N(S)`. -/
theorem cl_imp_wtcN (N : ℕ) (S : Set X) : P.CL S → P.WTCSetN N S := by
  intro hCL y hy
  obtain ⟨v, hvZ, hvS, hle⟩ := hCL y hy.1
  exact (iInf₂_le _ ⟨v, hvZ, hvS, rfl⟩).trans (EReal.coe_le_coe_iff.2 hle)

/-- `WTC_N(S) ⇔ WTC_N(S ∩ R_N)`. -/
theorem wtcN_iff_inter_reachN (N : ℕ) (S : Set X) :
    P.WTCSetN N S ↔ P.WTCSetN N (S ∩ P.reach N) := by
  constructor
  · intro h y hy
    rw [P.gamma_inter_reachN S hy.2]
    exact h y hy.1
  · intro h y hy
    have h' := h y ⟨hy, hy.2⟩
    rw [P.gamma_inter_reachN S hy.2] at h'
    exact h'

/-- If `inf Γ_S(y)` is attained for every `y ∈ S ∩ R_N` with
`Γ_S(y) ≠ ∅` (for instance if `U` is finite, `MPC.gamma_attained_of_finite`), then
`WTC_N(S) ⇔ CL(S ∩ R_N)`. -/
theorem wtcN_iff_cl_inter_reachN (N : ℕ) (S : Set X)
    (hatt : ∀ y ∈ S ∩ P.reach N, P.Gamma S y ≠ ∅ → InfAttained (P.Gamma S y)) :
    P.WTCSetN N S ↔ P.CL (S ∩ P.reach N) := by
  constructor
  · intro hW y hy
    have hle := hW y hy
    have hne : P.Gamma S y ≠ ∅ := by
      intro hempty
      rw [hempty] at hle
      simp at hle
    obtain ⟨c, ⟨v, hvZ, hvS, rfl⟩, hc⟩ := hatt y hy hne
    refine ⟨v, hvZ, ⟨hvS, P.reach_succ_subset N ⟨y, hy.2, v, hvZ, rfl⟩⟩, ?_⟩
    rw [← hc] at hle
    exact EReal.coe_le_coe_iff.1 hle
  · intro hCL
    exact (wtcN_iff_inter_reachN P N S).2 (cl_imp_wtcN P N _ hCL)

/-- `WTC_N(S) ⇒ WTC_M(S)` for `N ≤ M`, since `R_M ⊆ R_N`. -/
theorem wtcSetN_mono {N M : ℕ} (hNM : N ≤ M) (S : Set X) (h : P.WTCSetN N S) :
    P.WTCSetN M S :=
  fun y hy => h y ⟨hy.1, P.reach_antitone hNM hy.2⟩

/-- `W*_N ⊆ W*_M` for `N ≤ M`; in particular `W* = W*_1 ⊆ W*_N` for every `N ≥ 1`. -/
theorem wStarN_mono {N M : ℕ} (hNM : N ≤ M) : P.wStarN N ⊆ P.wStarN M :=
  Set.sUnion_mono fun S hS => wtcSetN_mono P hNM S hS

/-- `𝒲_N` is closed under arbitrary unions, and `W*_N ∈ 𝒲_N`. -/
theorem wtcFamilyN_sUnion (N : ℕ) :
    (∀ F ⊆ P.wtcFamilyN N, ⋃₀ F ∈ P.wtcFamilyN N) ∧ P.wStarN N ∈ P.wtcFamilyN N := by
  have h : ∀ F ⊆ P.wtcFamilyN N, ⋃₀ F ∈ P.wtcFamilyN N := by
    intro F hF y hy
    obtain ⟨⟨S, hSF, hyS⟩, hyR⟩ := hy
    have hS : P.WTCSetN N S := hF hSF
    exact le_trans (biInf_mono fun c hc => P.gamma_mono (Set.subset_sUnion_of_mem hSF) y hc)
      (hS y ⟨hyS, hyR⟩)
  exact ⟨h, h _ le_rfl⟩

/-- `C* ⊆ W*_N`. -/
theorem cStar_subset_wStarN (N : ℕ) : P.cStar ⊆ P.wStarN N :=
  Set.sUnion_mono fun S hS => cl_imp_wtcN P N S hS

/-- For every `S ∈ 𝒲_N` and every horizon `M`,
`X_M(P[S]) ⊆ X_M(P[W*_N])` and `V_M(P[S]) ≥ V_M(P[W*_N])`. -/
theorem largest_terminal_monoN (N : ℕ) :
    ∀ S ∈ P.wtcFamilyN N, ∀ M : ℕ,
      (P.withTerminal S).feasible M ⊆ (P.withTerminal (P.wStarN N)).feasible M ∧
        ∀ x, (P.withTerminal S).value M x ≥ (P.withTerminal (P.wStarN N)).value M x :=
  fun _ hS M => ⟨P.feasible_withTerminal_mono (Set.subset_sUnion_of_mem hS) M,
    fun x => P.value_withTerminal_anti (Set.subset_sUnion_of_mem hS) M x⟩

/-- If `inf Γ_{W*_N}(y)` is attained for every `y ∈ W*_N ∩ R_N`,
then `W*_N ∩ R_N = C* ∩ R_N`, and for every horizon `M ≥ N`, `P[W*_N]` and `P[C*]` have the same
admissible plans, costs and values. -/
theorem noGainN_of_attained (N : ℕ)
    (hatt : ∀ y ∈ P.wStarN N ∩ P.reach N, InfAttained (P.Gamma (P.wStarN N) y)) :
    P.wStarN N ∩ P.reach N = P.cStar ∩ P.reach N ∧
      ∀ M : ℕ, N ≤ M → ∀ x : X,
        (P.withTerminal (P.wStarN N)).admSet M x = (P.withTerminal P.cStar).admSet M x ∧
        (∀ u, (P.withTerminal (P.wStarN N)).cost M x u = (P.withTerminal P.cStar).cost M x u) ∧
        (P.withTerminal (P.wStarN N)).value M x = (P.withTerminal P.cStar).value M x := by
  have hW : P.WTCSetN N (P.wStarN N) := (wtcFamilyN_sUnion P N).2
  have hCL : P.CL (P.wStarN N ∩ P.reach N) :=
    (wtcN_iff_cl_inter_reachN P N _ fun y hy _ => hatt y hy).1 hW
  have hsub : P.wStarN N ∩ P.reach N ⊆ P.cStar := Set.subset_sUnion_of_mem hCL
  have heq : P.wStarN N ∩ P.reach N = P.cStar ∩ P.reach N :=
    Set.Subset.antisymm (fun y hy => ⟨hsub hy, hy.2⟩)
      (Set.inter_subset_inter_left _ (cStar_subset_wStarN P N))
  refine ⟨heq, fun M hM x => ?_⟩
  have h1 := P.admSet_withTerminal_inter (P.wStarN N) (P.reach N) (P.reach_antitone hM) x
  have h2 := P.admSet_withTerminal_inter P.cStar (P.reach N) (P.reach_antitone hM) x
  rw [heq] at h1
  have hA := h1.trans h2.symm
  exact ⟨hA, fun u => by rw [Problem.cost_withTerminal, Problem.cost_withTerminal],
    P.value_withTerminal_congr hA⟩

/-- `WTC_N(S)` gives the shift property of `P[S]` at every horizon `M ≥ N` with `M ≥ 1`; in
particular `P[W*_N]` has it (`MPC.wtcFamilyN_sUnion`). -/
theorem shiftProp_of_wtcSetN {N M : ℕ} [NeZero M] (hNM : N ≤ M) {S : Set X}
    (h : P.WTCSetN N S) : (P.withTerminal S).ShiftProp M :=
  shiftProp_of_wtc _ (wtc_mono _ hNM ((wtcSetN_iff_wtc P N S).1 h))

/-- For `GapExample.problem`, `W*_N = {0}` and `C* = ∅`, and
for every `M ≥ 1`, `X_M(P[W*_N]) = {0}` and `X_M(P[C*]) = ∅`. -/
theorem gapExampleN (N : ℕ) :
    GapExample.problem.wStarN N = {0} ∧ GapExample.problem.cStar = ∅ ∧
      ∀ M : ℕ, 1 ≤ M →
        (GapExample.problem.withTerminal (GapExample.problem.wStarN N)).feasible M = {0} ∧
          (GapExample.problem.withTerminal GapExample.problem.cStar).feasible M = ∅ := by
  obtain ⟨hW1, hC, hX⟩ := gapExample
  have hW0 : GapExample.problem.WTCSetN N {0} := by
    intro y _
    refine ereal_le_of_forall_pos_le_add fun δ hδ => ?_
    have hmem : δ ∈ GapExample.problem.Gamma {0} y :=
      ⟨δ, ⟨Subsingleton.elim _ _, hδ⟩, Subsingleton.elim _ _, add_zero δ⟩
    refine (iInf₂_le δ hmem).trans ?_
    exact EReal.coe_le_coe_iff.2 (le_of_eq (zero_add δ).symm)
  have hWN : GapExample.problem.wStarN N = {0} :=
    Set.Subset.antisymm (fun y _ => Subsingleton.elim y 0) (Set.subset_sUnion_of_mem hW0)
  refine ⟨hWN, hC, fun M hM => ?_⟩
  have h := hX M hM
  rw [hW1] at h
  rw [hWN]
  exact h

end MPC
