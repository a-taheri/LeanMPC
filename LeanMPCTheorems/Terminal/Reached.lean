module

public import LeanMPCTheorems.Ladder.Rungs

/-!
# Theorems 3.1–3.5: only reached terminal states matter

* D3: `MPC.Problem.withTerminal` (P[S]), `MPC.Problem.Gamma` (Γ_S(y)), `MPC.Problem.WTCSet`
  (WTC(S)), `MPC.Problem.CL` (CL(S)), `MPC.Problem.wtcFamily` (𝒲), `MPC.Problem.clFamily` (𝒞),
  `MPC.Problem.wStar` (W*), `MPC.Problem.cStar` (C*). "Attained" is `MPC.InfAttained`.
* Theorem 3.1 `MPC.reachedTerminal_eq`; 3.2 `MPC.cl_imp_wtc`, `MPC.wtc_iff_inter_reach`,
  `MPC.wtc_iff_cl_inter_reach` (with `MPC.gamma_attained_of_finite`); 3.3 `MPC.wtcFamily_sUnion`,
  `MPC.clFamily_sUnion`, `MPC.largest_terminal_mono`; 3.4 `MPC.noGain_of_attained`;
  3.5 `MPC.gapExample`.

The D3 remark "if `Nonempty (X → U)`, then CL(S) ⇔ some κ_f satisfies (4)–(6) on S for P[S]" is
`MPC.cl_iff_exists_terminalLaw`. Without the hypothesis
the remark is false (`MPC.cl_iff_exists_terminalLaw_needs_maps`).
-/

@[expose] public section

namespace MPC

namespace Problem

variable {X U : Type*} (P : Problem X U)

/-! ### D3 -/

/-- D3: `P[S]`, the problem with terminal set `S` (and the same `f`, `Z`, `ℓ`, `V_f`). -/
def withTerminal (S : Set X) : Problem X U where
  f := P.f
  Z := P.Z
  ℓ := P.ℓ
  Vf := P.Vf
  Xf := S

/-- D3: `Γ_S(y) = { ℓ(y,v) + V_f(f(y,v)) : (y,v) ∈ Z, f(y,v) ∈ S } ⊆ ℝ`. -/
def Gamma (S : Set X) (y : X) : Set ℝ :=
  {c | ∃ v, (y, v) ∈ P.Z ∧ P.f y v ∈ S ∧ P.ℓ y v + P.Vf (P.f y v) = c}

/-- D3: `WTC(S) :⇔ ∀ y ∈ S ∩ R, inf Γ_S(y) ≤ V_f(y)` (infimum in `EReal`). -/
def WTCSet (S : Set X) : Prop :=
  ∀ y ∈ S ∩ P.R, ⨅ c ∈ P.Gamma S y, (c : EReal) ≤ P.Vf y

/-- D3: `CL(S) :⇔ ∀ y ∈ S ∃ v: (y,v) ∈ Z ∧ f(y,v) ∈ S ∧ ℓ(y,v) + V_f(f(y,v)) ≤ V_f(y)`. -/
def CL (S : Set X) : Prop :=
  ∀ y ∈ S, ∃ v, (y, v) ∈ P.Z ∧ P.f y v ∈ S ∧ P.ℓ y v + P.Vf (P.f y v) ≤ P.Vf y

/-- D3: `𝒲 = { S : WTC(S) }`. -/
def wtcFamily : Set (Set X) :=
  {S | P.WTCSet S}

/-- D3: `𝒞 = { S : CL(S) }`. -/
def clFamily : Set (Set X) :=
  {S | P.CL S}

/-- D3: `W* = ⋃ 𝒲`. -/
def wStar : Set X :=
  ⋃₀ P.wtcFamily

/-- D3: `C* = ⋃ 𝒞`. -/
def cStar : Set X :=
  ⋃₀ P.clFamily

/-! ### `P[S]` has the dynamics, costs and reach sets of `P` -/

section WithTerminal

variable (S : Set X)

@[simp] theorem withTerminal_f : (P.withTerminal S).f = P.f := rfl
@[simp] theorem withTerminal_Z : (P.withTerminal S).Z = P.Z := rfl
@[simp] theorem withTerminal_ℓ : (P.withTerminal S).ℓ = P.ℓ := rfl
@[simp] theorem withTerminal_Vf : (P.withTerminal S).Vf = P.Vf := rfl
@[simp] theorem withTerminal_Xf : (P.withTerminal S).Xf = S := rfl

theorem prefixState_withTerminal {N : ℕ} (x : X) (u : Fin N → U) (i : ℕ) :
    (P.withTerminal S).prefixState x u i = P.prefixState x u i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases h : i < N
    · rw [prefixState_succ_of_lt _ _ _ h, prefixState_succ_of_lt _ _ _ h, ih]
      rfl
    · rw [prefixState_succ_of_le _ _ _ (Nat.not_lt.1 h), prefixState_succ_of_le _ _ _
        (Nat.not_lt.1 h), ih]

theorem finalState_withTerminal (N : ℕ) (x : X) (u : Fin N → U) :
    (P.withTerminal S).finalState N x u = P.finalState N x u := by
  rw [finalState_eq_prefixState, finalState_eq_prefixState, prefixState_withTerminal]

theorem cost_withTerminal (N : ℕ) (x : X) (u : Fin N → U) :
    (P.withTerminal S).cost N x u = P.cost N x u := by
  rw [cost_eq_explicit, cost_eq_explicit]
  simp only [prefixState_withTerminal, withTerminal_ℓ, withTerminal_Vf]

theorem pre_withTerminal_iff {N : ℕ} (x : X) (u : Fin N → U) :
    (P.withTerminal S).Pre N x u ↔ P.Pre N x u := by
  simp only [Pre, prefixState_withTerminal, withTerminal_Z]

theorem reach_withTerminal (b : ℕ) : (P.withTerminal S).reach b = P.reach b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    ext y
    simp only [mem_reach_succ, ih, withTerminal_Z, withTerminal_f]

theorem mem_admSet_withTerminal {N : ℕ} {x : X} {u : Fin N → U} :
    u ∈ (P.withTerminal S).admSet N x ↔ P.Pre N x u ∧ P.finalState N x u ∈ S := by
  rw [mem_admSet, adm_iff_pre, pre_withTerminal_iff, finalState_withTerminal, withTerminal_Xf]

end WithTerminal

theorem admSet_withTerminal_mono {S T : Set X} (h : S ⊆ T) (N : ℕ) (x : X) :
    (P.withTerminal S).admSet N x ⊆ (P.withTerminal T).admSet N x := fun _ hu =>
  (P.mem_admSet_withTerminal T).2
    ⟨((P.mem_admSet_withTerminal S).1 hu).1, h ((P.mem_admSet_withTerminal S).1 hu).2⟩

theorem feasible_withTerminal_mono {S T : Set X} (h : S ⊆ T) (N : ℕ) :
    (P.withTerminal S).feasible N ⊆ (P.withTerminal T).feasible N := fun x hx => by
  rw [mem_feasible_iff] at hx ⊢
  exact hx.mono (P.admSet_withTerminal_mono h N x)

theorem value_withTerminal_anti {S T : Set X} (h : S ⊆ T) (N : ℕ) (x : X) :
    (P.withTerminal T).value N x ≤ (P.withTerminal S).value N x := by
  simp only [value, cost_withTerminal]
  exact biInf_mono fun u hu => P.admSet_withTerminal_mono h N x hu

theorem value_withTerminal_congr {S T : Set X} {N : ℕ} {x : X}
    (h : (P.withTerminal S).admSet N x = (P.withTerminal T).admSet N x) :
    (P.withTerminal S).value N x = (P.withTerminal T).value N x := by
  simp only [value, h, cost_withTerminal]

/-- Intersecting the terminal set with any superset of `R_N` does not change `A_N(x)`. -/
theorem admSet_withTerminal_inter (S Q : Set X) {N : ℕ} (hQ : P.reach N ⊆ Q) (x : X) :
    (P.withTerminal S).admSet N x = (P.withTerminal (S ∩ Q)).admSet N x := by
  ext u
  rw [mem_admSet_withTerminal, mem_admSet_withTerminal]
  constructor
  · rintro ⟨hp, hS⟩
    exact ⟨hp, hS, hQ (P.finalState_mem_reach hp)⟩
  · rintro ⟨hp, hS, -⟩
    exact ⟨hp, hS⟩

theorem gamma_mono {S T : Set X} (h : S ⊆ T) (y : X) : P.Gamma S y ⊆ P.Gamma T y := by
  rintro c ⟨v, hvZ, hvS, rfl⟩
  exact ⟨v, hvZ, h hvS, rfl⟩

/-- Successors are reached: `Γ_{S ∩ R}(y) = Γ_S(y)`. -/
theorem gamma_inter_reach (S : Set X) (y : X) : P.Gamma (S ∩ P.R) y = P.Gamma S y := by
  ext c
  constructor
  · rintro ⟨v, hvZ, hvS, rfl⟩
    exact ⟨v, hvZ, hvS.1, rfl⟩
  · rintro ⟨v, hvZ, hvS, rfl⟩
    exact ⟨v, hvZ, ⟨hvS, y, Set.mem_univ y, v, hvZ, rfl⟩, rfl⟩

end Problem

/-! ### Theorems 3.1–3.5 -/

variable {X U : Type*} (P : Problem X U)

/-- Theorem 3.1: for every `S ⊆ X`, every `N ≥ 1` and every `x`, `P[S]` and `P[S ∩ R_N]` have the
same admissible plans at `x`, the same costs and the same value `V_N(x)`; the same holds for
`P[S]` and `P[S ∩ R]`. -/
theorem reachedTerminal_eq (S : Set X) (N : ℕ) (hN : 1 ≤ N) (x : X) :
    ((P.withTerminal S).admSet N x = (P.withTerminal (S ∩ P.reach N)).admSet N x ∧
      (∀ u, (P.withTerminal S).cost N x u = (P.withTerminal (S ∩ P.reach N)).cost N x u) ∧
      (P.withTerminal S).value N x = (P.withTerminal (S ∩ P.reach N)).value N x) ∧
    ((P.withTerminal S).admSet N x = (P.withTerminal (S ∩ P.R)).admSet N x ∧
      (∀ u, (P.withTerminal S).cost N x u = (P.withTerminal (S ∩ P.R)).cost N x u) ∧
      (P.withTerminal S).value N x = (P.withTerminal (S ∩ P.R)).value N x) := by
  have hR : P.reach N ⊆ P.R := P.reach_antitone hN
  have h1 := P.admSet_withTerminal_inter S (P.reach N) le_rfl x
  have h2 := P.admSet_withTerminal_inter S P.R hR x
  exact ⟨⟨h1, fun u => by rw [Problem.cost_withTerminal, Problem.cost_withTerminal],
      P.value_withTerminal_congr h1⟩,
    ⟨h2, fun u => by rw [Problem.cost_withTerminal, Problem.cost_withTerminal],
      P.value_withTerminal_congr h2⟩⟩

/-- Theorem 3.2: `CL(S) ⇒ WTC(S)`. -/
theorem cl_imp_wtc (S : Set X) : P.CL S → P.WTCSet S := by
  intro hCL y hy
  obtain ⟨v, hvZ, hvS, hle⟩ := hCL y hy.1
  exact (iInf₂_le _ ⟨v, hvZ, hvS, rfl⟩).trans (EReal.coe_le_coe_iff.2 hle)

/-- Theorem 3.2: `WTC(S) ⇔ WTC(S ∩ R)`. -/
theorem wtc_iff_inter_reach (S : Set X) : P.WTCSet S ↔ P.WTCSet (S ∩ P.R) := by
  simp only [Problem.WTCSet, P.gamma_inter_reach, Set.inter_assoc, Set.inter_self]

/-- Theorem 3.2: if `inf Γ_S(y)` is attained for every `y ∈ S ∩ R` with `Γ_S(y) ≠ ∅`, then
`WTC(S) ⇔ CL(S ∩ R)`. -/
theorem wtc_iff_cl_inter_reach (S : Set X)
    (hatt : ∀ y ∈ S ∩ P.R, P.Gamma S y ≠ ∅ → InfAttained (P.Gamma S y)) :
    P.WTCSet S ↔ P.CL (S ∩ P.R) := by
  constructor
  · intro hW y hy
    have hle := hW y hy
    have hne : P.Gamma S y ≠ ∅ := by
      intro hempty
      rw [hempty] at hle
      simp at hle
    obtain ⟨c, ⟨v, hvZ, hvS, rfl⟩, hc⟩ := hatt y hy hne
    refine ⟨v, hvZ, ⟨hvS, y, Set.mem_univ y, v, hvZ, rfl⟩, ?_⟩
    rw [← hc] at hle
    exact EReal.coe_le_coe_iff.1 hle
  · intro hCL
    exact (wtc_iff_inter_reach P S).2 (cl_imp_wtc P _ hCL)

/-- Theorem 3.2 ("this holds in particular when U is finite"): if `U` is finite and
`Γ_S(y) ≠ ∅`, then `inf Γ_S(y)` is attained. -/
theorem gamma_attained_of_finite [Finite U] (S : Set X) (y : X) (h : P.Gamma S y ≠ ∅) :
    InfAttained (P.Gamma S y) := by
  refine infAttained_of_finite ?_ (Set.nonempty_iff_ne_empty.2 h)
  refine (Set.finite_range fun v : U => P.ℓ y v + P.Vf (P.f y v)).subset ?_
  rintro c ⟨v, -, -, rfl⟩
  exact ⟨v, rfl⟩

/-- D3 (remark): if some map `X → U` exists, then `CL(S)` holds iff some `κ_f` satisfies (4)–(6)
on `S` for `P[S]`. Without the hypothesis `Nonempty (X → U)`
the remark is false (`MPC.cl_iff_exists_terminalLaw_needs_maps`). -/
theorem cl_iff_exists_terminalLaw (hXU : Nonempty (X → U)) (S : Set X) :
    P.CL S ↔ ∃ κf : X → U, (P.withTerminal S).TerminalLaw κf S := by
  classical
  constructor
  · intro hCL
    obtain ⟨κ₀⟩ := hXU
    refine ⟨fun y => if h : y ∈ S then Classical.choose (hCL y h) else κ₀ y, fun y hy => ?_⟩
    have hκ : (if h : y ∈ S then Classical.choose (hCL y h) else κ₀ y) =
        Classical.choose (hCL y hy) := dite_eq_left hy
    rw [Problem.TerminalLawAt, hκ]
    exact Classical.choose_spec (hCL y hy)
  · rintro ⟨κf, hκ⟩ y hy
    exact ⟨κf y, hκ y hy⟩

/-- The hypothesis `Nonempty (X → U)` of `cl_iff_exists_terminalLaw` cannot be dropped:
for `X = Unit`, `U = Empty` and `S = ∅`, `CL(∅)` holds but there is no map `X → U`. -/
theorem cl_iff_exists_terminalLaw_needs_maps :
    ∃ (P : Problem Unit Empty) (S : Set Unit),
      P.CL S ∧ ¬ ∃ κf : Unit → Empty, (P.withTerminal S).TerminalLaw κf S :=
  ⟨⟨fun x _ => x, ∅, fun _ e => e.elim, fun _ => 0, ∅⟩, ∅, fun y hy => by simp at hy,
    fun ⟨κf, _⟩ => (κf ()).elim⟩

/-- Theorem 3.3: `𝒲` is closed under arbitrary unions, and `W* ∈ 𝒲`. -/
theorem wtcFamily_sUnion :
    (∀ F ⊆ P.wtcFamily, ⋃₀ F ∈ P.wtcFamily) ∧ P.wStar ∈ P.wtcFamily := by
  have h : ∀ F ⊆ P.wtcFamily, ⋃₀ F ∈ P.wtcFamily := by
    intro F hF y hy
    obtain ⟨⟨S, hSF, hyS⟩, hyR⟩ := hy
    have hS : P.WTCSet S := hF hSF
    exact le_trans (biInf_mono fun c hc => P.gamma_mono (Set.subset_sUnion_of_mem hSF) y hc)
      (hS y ⟨hyS, hyR⟩)
  exact ⟨h, h _ le_rfl⟩

/-- Theorem 3.3: `𝒞` is closed under arbitrary unions, `C* ∈ 𝒞`, and `C* ⊆ W*`. -/
theorem clFamily_sUnion :
    (∀ F ⊆ P.clFamily, ⋃₀ F ∈ P.clFamily) ∧ P.cStar ∈ P.clFamily ∧ P.cStar ⊆ P.wStar := by
  have h : ∀ F ⊆ P.clFamily, ⋃₀ F ∈ P.clFamily := by
    rintro F hF y ⟨S, hSF, hyS⟩
    have hS : P.CL S := hF hSF
    obtain ⟨v, hvZ, hvS, hle⟩ := hS y hyS
    exact ⟨v, hvZ, ⟨S, hSF, hvS⟩, hle⟩
  exact ⟨h, h _ le_rfl, Set.sUnion_mono fun S hS => cl_imp_wtc P S hS⟩

/-- Theorem 3.3: for every `S ∈ 𝒲` and `N ≥ 1`, `X_N(P[S]) ⊆ X_N(P[W*])` and
`V_N(P[S]) ≥ V_N(P[W*])`; the same holds for `𝒞` and `C*`. -/
theorem largest_terminal_mono :
    (∀ S ∈ P.wtcFamily, ∀ N : ℕ, 1 ≤ N →
      (P.withTerminal S).feasible N ⊆ (P.withTerminal P.wStar).feasible N ∧
        ∀ x, (P.withTerminal S).value N x ≥ (P.withTerminal P.wStar).value N x) ∧
    (∀ S ∈ P.clFamily, ∀ N : ℕ, 1 ≤ N →
      (P.withTerminal S).feasible N ⊆ (P.withTerminal P.cStar).feasible N ∧
        ∀ x, (P.withTerminal S).value N x ≥ (P.withTerminal P.cStar).value N x) :=
  ⟨fun _ hS N _ => ⟨P.feasible_withTerminal_mono (Set.subset_sUnion_of_mem hS) N,
      fun x => P.value_withTerminal_anti (Set.subset_sUnion_of_mem hS) N x⟩,
    fun _ hS N _ => ⟨P.feasible_withTerminal_mono (Set.subset_sUnion_of_mem hS) N,
      fun x => P.value_withTerminal_anti (Set.subset_sUnion_of_mem hS) N x⟩⟩

/-- Theorem 3.4: if `inf Γ_{W*}(y)` is attained for every `y ∈ W* ∩ R`, then
`W* ∩ R = C* ∩ R`, and for every `N ≥ 1`, `P[W*]` and `P[C*]` have the same admissible plans,
costs and values. -/
theorem noGain_of_attained (hatt : ∀ y ∈ P.wStar ∩ P.R, InfAttained (P.Gamma P.wStar y)) :
    P.wStar ∩ P.R = P.cStar ∩ P.R ∧
      ∀ N : ℕ, 1 ≤ N → ∀ x : X,
        (P.withTerminal P.wStar).admSet N x = (P.withTerminal P.cStar).admSet N x ∧
        (∀ u, (P.withTerminal P.wStar).cost N x u = (P.withTerminal P.cStar).cost N x u) ∧
        (P.withTerminal P.wStar).value N x = (P.withTerminal P.cStar).value N x := by
  have hW : P.WTCSet P.wStar := (wtcFamily_sUnion P).2
  have hCL : P.CL (P.wStar ∩ P.R) :=
    (wtc_iff_cl_inter_reach P _ fun y hy _ => hatt y hy).1 hW
  have hsub : P.wStar ∩ P.R ⊆ P.cStar := Set.subset_sUnion_of_mem hCL
  have heq : P.wStar ∩ P.R = P.cStar ∩ P.R :=
    Set.Subset.antisymm (fun y hy => ⟨hsub hy, hy.2⟩)
      (Set.inter_subset_inter_left _ (clFamily_sUnion P).2.2)
  refine ⟨heq, fun N hN x => ?_⟩
  have h1 := (reachedTerminal_eq P P.wStar N hN x).2
  have h2 := (reachedTerminal_eq P P.cStar N hN x).2
  rw [heq] at h1
  exact ⟨h1.1.trans h2.1.symm, fun u => (h1.2.1 u).trans (h2.2.1 u).symm,
    h1.2.2.trans h2.2.2.symm⟩

namespace GapExample

/-- Theorem 3.5 (data): the one-point state type `X = {0}` (`Fin 1`), `U = ℝ`, `f ≡ 0`,
`Z = { (0,u) : u > 0 }`, `ℓ(0,u) = u`, `V_f ≡ 0`. The terminal set of the underlying problem is
irrelevant (only the problems `P[S]` occur); it is `Set.univ`. -/
def problem : Problem (Fin 1) ℝ where
  f := fun _ _ => 0
  Z := {p | p.1 = 0 ∧ 0 < p.2}
  ℓ := fun _ u => u
  Vf := fun _ => 0
  Xf := Set.univ

end GapExample

/-- Theorem 3.5 (gap without attainment): for the problem `GapExample.problem`, `W* = {0}` and
`C* = ∅`, and for every `N ≥ 1`, `X_N(P[W*]) = {0}` and `X_N(P[C*]) = ∅`. -/
theorem gapExample :
    GapExample.problem.wStar = {0} ∧ GapExample.problem.cStar = ∅ ∧
      ∀ N : ℕ, 1 ≤ N →
        (GapExample.problem.withTerminal GapExample.problem.wStar).feasible N = {0} ∧
          (GapExample.problem.withTerminal GapExample.problem.cStar).feasible N = ∅ := by
  set P := GapExample.problem with hP
  have hW0 : P.WTCSet {0} := by
    intro y _
    refine ereal_le_of_forall_pos_le_add fun δ hδ => ?_
    have hmem : δ ∈ P.Gamma {0} y :=
      ⟨δ, ⟨Subsingleton.elim _ _, hδ⟩, Subsingleton.elim _ _, add_zero δ⟩
    refine (iInf₂_le δ hmem).trans ?_
    exact EReal.coe_le_coe_iff.2 (le_of_eq (zero_add δ).symm)
  have hwStar : P.wStar = {0} :=
    Set.Subset.antisymm (fun y _ => Subsingleton.elim y 0) (Set.subset_sUnion_of_mem hW0)
  have hcl : ∀ S ∈ P.clFamily, S = ∅ := by
    intro S hS
    refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
    have hS' : P.CL S := hS
    obtain ⟨v, ⟨-, hv⟩, -, hle⟩ := hS' y hy
    have hle' : v + 0 ≤ 0 := hle
    linarith
  have hcStar : P.cStar = ∅ := Set.sUnion_eq_empty.2 hcl
  refine ⟨hwStar, hcStar, fun N _ => ⟨?_, ?_⟩⟩
  · rw [hwStar]
    refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun y _ => Subsingleton.elim y 0⟩
    rw [Problem.mem_feasible_iff]
    exact ⟨fun _ => 1, (P.mem_admSet_withTerminal {0}).2
      ⟨fun _ => ⟨Subsingleton.elim _ _, one_pos⟩, Subsingleton.elim _ _⟩⟩
  · rw [hcStar]
    refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
    obtain ⟨u, hu⟩ := (Problem.mem_feasible_iff _).1 hy
    exact ((P.mem_admSet_withTerminal ∅).1 hu).2

end MPC
