module

public import LeanMPCTheorems.Terminal.Reached
public import LeanMPCTheorems.Committed
public import LeanMPCTheorems.Ladder.Onsets
public import LeanMPCTheorems.Terminal.Example1
public import LeanMPCTheorems.Robust.Counter
public import LeanMPCTheorems.Robust.Nominal
public import LeanMPCTheorems.Sampled.Rotation
public import LeanMPCTheorems.Robust.MinMax

/-!
# Worked examples

Each example C1.1–C6.1 is a concrete system with known values; the examples are listed in
`MPC_Six_Theorems_Statements.md` (section 8).

The theorem `MPC.Controls.Cx_y` proves the facts of row Cx.y of that table; for example,
`MPC.Controls.C1_1` proves those of C1.1.

The digraphs of C1.2–C1.4 have vertex types `Fin 4` / `Fin 2` and edge relations given by
`Finset`s; their feasible and reach sets are computed with `Digraph.iterF`/`Digraph.iterR` and
checked by `decide`.
-/

@[expose] public section

namespace MPC.Controls

/-- Example C3.1 (the system of Theorem 3.5): `WTC({0})` holds and `CL({0})` fails. -/
theorem C3_1 : GapExample.problem.WTCSet {0} ∧ ¬ GapExample.problem.CL {0} := by
  constructor
  · intro y _
    refine ereal_le_of_forall_pos_le_add fun δ hδ => ?_
    have hmem : δ ∈ GapExample.problem.Gamma {0} y :=
      ⟨δ, ⟨Subsingleton.elim _ _, hδ⟩, Subsingleton.elim _ _, add_zero δ⟩
    refine (iInf₂_le δ hmem).trans ?_
    exact EReal.coe_le_coe_iff.2 (le_of_eq (zero_add δ).symm)
  · intro h
    obtain ⟨v, ⟨-, hv⟩, -, hle⟩ := h 0 rfl
    have hle' : v + 0 ≤ 0 := hle
    linarith

/-! ### Examples C4.1 and C4.2 (Theorem 4)

Both systems have one input at every state (`U = Unit`) and two disturbances (`W = Bool`, with
`W(x,u) = Bool`); the disturbance only matters at `x`, where it selects the successor. -/

theorem iSup_univ_bool (G : Bool → EReal) :
    ⨆ (w : Bool) (_ : w ∈ (Set.univ : Set Bool)), G w = G true ⊔ G false := by
  simp [iSup_bool_eq]

/-- Robust Bellman (Lemma 4.0) for one input and `W(x,u) = Bool`:
`V^r_{N+1}(z) = ℓ(z) + max(V^r_N(f(z,true)), V^r_N(f(z,false)))`. -/
theorem value_succ_unit_bool {X : Type} (P : RobustProblem X Unit Bool)
    (hZ : ∀ z, (z, ()) ∈ P.Z) (hW : ∀ z, P.Wd z () = Set.univ) (N : ℕ) (z : X) :
    P.value (N + 1) z =
      (P.ℓ z () : EReal) + (P.value N (P.f z () true) ⊔ P.value N (P.f z () false)) := by
  rw [Robust.value_succ]
  apply le_antisymm
  · refine (iInf₂_le () (hZ z)).trans (le_of_eq ?_)
    rw [hW z, iSup_univ_bool]
  · refine le_iInf₂ fun u _ => ?_
    cases u
    rw [hW z, iSup_univ_bool]

/-- The states `x, y₁, y₂, s` of the system `E_R` (example C4.1). -/
inductive ERState
  | x | y₁ | y₂ | s

/-- Example C4.1, the system `E_R`: the input of `x` has successors `{y₁, y₂}` (`ℓ = 0`);
the inputs `y₁ → y₁` (`ℓ = 0`), `y₂ → s` (`ℓ = 1`), `s → s` (`ℓ = 0`);
`X_f = {y₁, y₂, s}`, `V_f(y₁) = 5`, `V_f(y₂) = V_f(s) = 0` (and `V_f(x) = 0`, irrelevant since
`x ∉ X_f`). -/
def ER : RobustProblem ERState Unit Bool where
  f z _ w := match z with
    | .x => if w then .y₁ else .y₂
    | .y₁ => .y₁
    | .y₂ => .s
    | .s => .s
  Z := Set.univ
  Wd _ _ := Set.univ
  Wne _ _ _ := Set.univ_nonempty
  ℓ z _ := match z with
    | .y₂ => 1
    | _ => 0
  Vf z := match z with
    | .y₁ => 5
    | _ => 0
  Xf := {.y₁, .y₂, .s}

theorem ER_value_succ (N : ℕ) (z : ERState) :
    ER.value (N + 1) z =
      (ER.ℓ z () : EReal) + (ER.value N (ER.f z () true) ⊔ ER.value N (ER.f z () false)) :=
  value_succ_unit_bool ER (fun _ => Set.mem_univ _) (fun _ => rfl) N z

theorem ER_value_zero :
    ER.value 0 .x = ⊤ ∧ ER.value 0 .y₁ = 5 ∧ ER.value 0 .y₂ = 0 ∧ ER.value 0 .s = 0 :=
  ⟨ER.value_zero_of_notMem (by simp [ER]),
    (ER.value_zero_of_mem (x := .y₁) (by simp [ER])).trans rfl,
    (ER.value_zero_of_mem (x := .y₂) (by simp [ER])).trans rfl,
    (ER.value_zero_of_mem (x := .s) (by simp [ER])).trans rfl⟩

theorem ER_value_one :
    ER.value 1 .x = 5 ∧ ER.value 1 .y₁ = 5 ∧ ER.value 1 .y₂ = 1 ∧ ER.value 1 .s = 0 := by
  obtain ⟨-, h0y₁, h0y₂, h0s⟩ := ER_value_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ER_value_succ 0 .x]
    change ((0 : ℝ) : EReal) + (ER.value 0 .y₁ ⊔ ER.value 0 .y₂) = 5
    rw [h0y₁, h0y₂]
    simp
  · rw [ER_value_succ 0 .y₁]
    change ((0 : ℝ) : EReal) + (ER.value 0 .y₁ ⊔ ER.value 0 .y₁) = 5
    rw [h0y₁]
    simp
  · rw [ER_value_succ 0 .y₂]
    change ((1 : ℝ) : EReal) + (ER.value 0 .s ⊔ ER.value 0 .s) = 1
    rw [h0s]
    simp
  · rw [ER_value_succ 0 .s]
    change ((0 : ℝ) : EReal) + (ER.value 0 .s ⊔ ER.value 0 .s) = 0
    rw [h0s]
    simp

theorem ER_value_two :
    ER.value 2 .x = 5 ∧ ER.value 2 .y₁ = 5 ∧ ER.value 2 .y₂ = 1 ∧ ER.value 2 .s = 0 := by
  obtain ⟨h1x, h1y₁, h1y₂, h1s⟩ := ER_value_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ER_value_succ 1 .x]
    change ((0 : ℝ) : EReal) + (ER.value 1 .y₁ ⊔ ER.value 1 .y₂) = 5
    rw [h1y₁, h1y₂, max_eq_left (by norm_num)]
    simp
  · rw [ER_value_succ 1 .y₁]
    change ((0 : ℝ) : EReal) + (ER.value 1 .y₁ ⊔ ER.value 1 .y₁) = 5
    rw [h1y₁]
    simp
  · rw [ER_value_succ 1 .y₂]
    change ((1 : ℝ) : EReal) + (ER.value 1 .s ⊔ ER.value 1 .s) = 1
    rw [h1s]
    simp
  · rw [ER_value_succ 1 .s]
    change ((0 : ℝ) : EReal) + (ER.value 1 .s ⊔ ER.value 1 .s) = 0
    rw [h1s]
    simp

theorem ER_sigma_one : ER.SigmaCond 1 := by
  obtain ⟨-, h0y₁, h0y₂, h0s⟩ := ER_value_zero
  obtain ⟨-, h1y₁, h1y₂, h1s⟩ := ER_value_one
  intro z u _
  cases u
  change ⨆ (w : Bool) (_ : w ∈ (Set.univ : Set Bool)), ER.value 1 (ER.f z () w) ≤
    ⨆ (w : Bool) (_ : w ∈ (Set.univ : Set Bool)), ER.value 0 (ER.f z () w)
  rw [iSup_univ_bool, iSup_univ_bool]
  cases z
  · change ER.value 1 .y₁ ⊔ ER.value 1 .y₂ ≤ ER.value 0 .y₁ ⊔ ER.value 0 .y₂
    rw [h1y₁, h1y₂, h0y₁, h0y₂, max_eq_left (by norm_num), max_eq_left (by norm_num)]
  · change ER.value 1 .y₁ ⊔ ER.value 1 .y₁ ≤ ER.value 0 .y₁ ⊔ ER.value 0 .y₁
    rw [h1y₁, h0y₁]
  · change ER.value 1 .s ⊔ ER.value 1 .s ≤ ER.value 0 .s ⊔ ER.value 0 .s
    rw [h1s, h0s]
  · change ER.value 1 .s ⊔ ER.value 1 .s ≤ ER.value 0 .s ⊔ ER.value 0 .s
    rw [h1s, h0s]

/-- Example C4.1 (`E_R`): `V^r_0 = (⊤,5,0,0)` and `V^r_1 = V^r_2 = (5,5,1,0)` on
`(x, y₁, y₂, s)`; `Σ_1` and `RS_1` hold; `P_1` fails at `y₂`. -/
theorem C4_1 :
    (ER.value 0 .x = ⊤ ∧ ER.value 0 .y₁ = 5 ∧ ER.value 0 .y₂ = 0 ∧ ER.value 0 .s = 0) ∧
    (ER.value 1 .x = 5 ∧ ER.value 1 .y₁ = 5 ∧ ER.value 1 .y₂ = 1 ∧ ER.value 1 .s = 0) ∧
    (ER.value 2 .x = 5 ∧ ER.value 2 .y₁ = 5 ∧ ER.value 2 .y₂ = 1 ∧ ER.value 2 .s = 0) ∧
    ER.SigmaCond 1 ∧ ER.RS 1 ∧
    (ERState.y₂ ∈ ER.Rr ∧ ¬ ER.value 1 .y₂ ≤ ER.value 0 .y₂) ∧ ¬ ER.Pointwise 1 := by
  have hmem : ERState.y₂ ∈ ER.Rr :=
    ER.mem_Rr (x := .x) (u := ()) (w := false) (Set.mem_univ _) (Set.mem_univ _)
  have hnot : ¬ ER.value 1 .y₂ ≤ ER.value 0 .y₂ := by
    rw [ER_value_one.2.2.1, ER_value_zero.2.2.1]
    norm_num
  exact ⟨ER_value_zero, ER_value_one, ER_value_two, ER_sigma_one,
    (Robust.rs_iff_sigma ER 1).2 ER_sigma_one, ⟨hmem, hnot⟩, fun h => hnot (h .y₂ hmem)⟩

/-- The states `x, y₁, y₂` of the system of example C4.2. -/
inductive ER2State
  | x | y₁ | y₂

/-- Example C4.2, the system: `x` has one input with successors `{y₁, y₂}`; `y₁` and `y₂` have no
inputs; `X_f = {y₂}`; `ℓ ≡ 0`, `V_f ≡ 0`. -/
def ER2 : RobustProblem ER2State Unit Bool where
  f z _ w := match z with
    | .x => if w then .y₁ else .y₂
    | .y₁ => .y₁
    | .y₂ => .y₂
  Z := {p | p.1 = .x}
  Wd _ _ := Set.univ
  Wne _ _ _ := Set.univ_nonempty
  ℓ _ _ := 0
  Vf _ := 0
  Xf := {.y₂}

/-- Example C4.2: `Σ_1` holds and `P_1` fails. -/
theorem C4_2 : ER2.SigmaCond 1 ∧ ¬ ER2.Pointwise 1 := by
  have h0y₁ : ER2.value 0 .y₁ = ⊤ := ER2.value_zero_of_notMem (by simp [ER2])
  have h0y₂ : ER2.value 0 .y₂ = 0 := (ER2.value_zero_of_mem (x := .y₂) (by simp [ER2])).trans rfl
  have h1y₂ : ER2.value 1 .y₂ = ⊤ := ER2.value_eq_top_of_notMem fun ⟨π⟩ => by
    cases π with
    | node u hu σ => exact absurd hu (by simp [ER2])
  refine ⟨fun z u hzu => ?_, fun h => ?_⟩
  · have hz : z = .x := hzu
    subst hz
    calc ⨆ (w : Bool) (_ : w ∈ ER2.Wd .x u), ER2.value 1 (ER2.f .x u w) ≤ ⊤ := le_top
      _ = ER2.value 0 (ER2.f .x u true) := h0y₁.symm
      _ ≤ ⨆ (w : Bool) (_ : w ∈ ER2.Wd .x u), ER2.value (1 - 1) (ER2.f .x u w) :=
          le_iSup₂ (f := fun w (_ : w ∈ ER2.Wd .x u) => ER2.value (1 - 1) (ER2.f .x u w))
            true (Set.mem_univ _)
  · have hmem : ER2State.y₂ ∈ ER2.Rr :=
      ER2.mem_Rr (x := .x) (u := ()) (w := false) rfl (Set.mem_univ _)
    have hle := h .y₂ hmem
    rw [h1y₂, show ER2.value (1 - 1) .y₂ = 0 from h0y₂] at hle
    exact absurd hle (not_le.2 (EReal.coe_lt_top 0))

/-! ### Example C1.1 (E1, Theorem 1.5) -/

/-- Example C1.1 (E1): `(0,N) ∉ 𝒯` for every `N`; `(1,1) ∈ 𝒯`; `β = (∞, 0, 0, …)`;
`S_1` fails and `S_2` holds; `N_S = 2` and `N_T = ∞`. -/
theorem C1_1 :
    (∀ N : ℕ, (0, N) ∉ E1.problem.trueRungs) ∧ (1, 1) ∈ E1.problem.trueRungs ∧
      (E1.problem.profile 0 = ⊤ ∧ ∀ a : ℕ, 1 ≤ a → E1.problem.profile a = 0) ∧
      ¬ E1.problem.ShiftProp 1 ∧ E1.problem.ShiftProp 2 ∧
      E1.problem.onsetS = 2 ∧ E1.problem.onsetT = ⊤ := by
  obtain ⟨hS, hT⟩ := E1.onsets
  refine ⟨fun N h => ?_, ?_, ⟨?_, fun a ha => ?_⟩, fun h => ?_, ?_, hS, hT⟩
  · rw [E1.trueRungs] at h
    exact absurd h.2 (by norm_num)
  · rw [E1.trueRungs]
    exact ⟨show 1 ≤ 1 from le_rfl, le_rfl⟩
  · exact (E1.problem.profile_eq_top_iff 0).2 fun b h => absurd ((E1.rung_iff 0 b).1 h) (by norm_num)
  · have h := (E1.problem.profile_le_iff a 0).2 ((E1.rung_iff a 0).2 ha)
    rw [Nat.cast_zero] at h
    exact nonpos_iff_eq_zero.1 h
  · have h1 := (shiftProp_iff_onsetS_le E1.problem 1).1 h
    rw [hS, Nat.cast_one] at h1
    exact absurd h1 (by decide)
  · refine (shiftProp_iff_onsetS_le E1.problem 2).2 ?_
    rw [hS]
    exact_mod_cast le_rfl

/-- Consequences of `𝒯 = ↑(0,k)` (`k ≥ 1`): `β_a = k − a`, `N_S = N_T = k`. -/
theorem profile_onsets_of_principal {X U : Type*} (P : Problem X U) {k : ℕ} (hk : 1 ≤ k)
    (h : P.trueRungs = principalUpSet (0, k)) :
    (∀ a : ℕ, P.profile a = ((k - a : ℕ) : ℕ∞)) ∧ P.onsetS = k ∧ P.onsetT = k :=
  ⟨fun a => by rw [profile_eq_profileOf_trueRungs, h, profileOf_principalUpSet],
    onsets_of_trueRungs_eq_principal P hk h⟩

/-! ### Example C1.2 (LeanMPC paper §9.5) -/

namespace C12

/-- The edges `E = {(0,0), (1,2), (2,0), (3,1)}` of example C1.2. -/
def edges : Finset (Fin 4 × Fin 4) :=
  {(0, 0), (1, 2), (2, 0), (3, 1)}

/-- The edge relation of example C1.2. -/
def E (x y : Fin 4) : Prop :=
  (x, y) ∈ edges

instance : DecidableRel E := fun x y => inferInstanceAs (Decidable ((x, y) ∈ edges))

/-- Example C1.2: `P(V, E, T)` with `V = {0,1,2,3}` and `T = {0,1}`. -/
abbrev problem : Problem (Fin 4) (Fin 4) :=
  Digraph.problem (Fin 4) E {0, 1}

theorem feasible_zero : problem.feasible 0 = ↑({0, 1} : Finset (Fin 4)) := by
  rw [Digraph.feasible_zero]
  simp

theorem rung_iff (a b : ℕ) : problem.Rung a b ↔ 2 ≤ a + b :=
  Digraph.rung_iff_le_add E {0, 1} feasible_zero (K := 3) (by norm_num) (by decide) (by decide)
    (by decide) a b

end C12

/-- Example C1.2: `R = {0,1,2}`, `R_2 = {0,2}`, `X_1 = {0,2,3}`, `X_2 = {0,1,2}`;
`𝒯 = ↑(0,2)`; `β = (2,1,0,0,…)` (i.e. `β_a = 2 − a`); `N_S = N_T = 2`. -/
theorem C1_2 :
    C12.problem.R = {0, 1, 2} ∧ C12.problem.reach 2 = {0, 2} ∧
      C12.problem.feasible 1 = {0, 2, 3} ∧ C12.problem.feasible 2 = {0, 1, 2} ∧
      C12.problem.trueRungs = principalUpSet (0, 2) ∧
      (∀ a : ℕ, C12.problem.profile a = ((2 - a : ℕ) : ℕ∞)) ∧
      C12.problem.onsetS = 2 ∧ C12.problem.onsetT = 2 := by
  have hT := trueRungs_eq_principal_of C12.problem C12.rung_iff
  obtain ⟨hβ, hS, hN⟩ := profile_onsets_of_principal C12.problem (by norm_num) hT
  refine ⟨?_, ?_, ?_, ?_, hT, hβ, by exact_mod_cast hS, by exact_mod_cast hN⟩
  · rw [Problem.R, Digraph.reach_eq_iterR, show Digraph.iterR C12.E 1 = {0, 1, 2} by decide]
    simp
  · rw [Digraph.reach_eq_iterR, show Digraph.iterR C12.E 2 = {0, 2} by decide]
    simp
  · rw [Digraph.feasible_eq_iterF C12.E _ C12.feasible_zero,
      show Digraph.iterF C12.E {0, 1} 1 = {0, 2, 3} by decide]
    simp
  · rw [Digraph.feasible_eq_iterF C12.E _ C12.feasible_zero,
      show Digraph.iterF C12.E {0, 1} 2 = {0, 1, 2} by decide]
    simp

/-! ### Example C1.3 (2-cycle) -/

namespace C13

/-- The edges `E = {(0,1), (1,0)}` of example C1.3. -/
def edges : Finset (Fin 2 × Fin 2) :=
  {(0, 1), (1, 0)}

/-- The edge relation of example C1.3. -/
def E (x y : Fin 2) : Prop :=
  (x, y) ∈ edges

instance : DecidableRel E := fun x y => inferInstanceAs (Decidable ((x, y) ∈ edges))

/-- Example C1.3: the 2-cycle `P(V, E, T)` with `V = {0,1}` and `T = {0}`. -/
abbrev problem : Problem (Fin 2) (Fin 2) :=
  Digraph.problem (Fin 2) E {0}

theorem feasible_zero : problem.feasible 0 = ↑({0} : Finset (Fin 2)) := by
  rw [Digraph.feasible_zero, Finset.coe_singleton]

theorem iterF_add_two (m : ℕ) : Digraph.iterF E {0} (m + 2) = Digraph.iterF E {0} m := by
  rw [Digraph.iterF, Digraph.iterF, Function.iterate_add_apply,
    show (Digraph.stepF E)^[2] {0} = {0} by decide]

theorem iterF_mod : ∀ n : ℕ, Digraph.iterF E {0} n = Digraph.iterF E {0} (n % 2)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by rw [iterF_add_two, iterF_mod n, Nat.add_mod_right]

/-- The feasible sets alternate (`X_{2m} = {0}`, `X_{2m+1} = {1}`), so no rung holds. -/
theorem not_rung (a b : ℕ) : ¬ problem.Rung a b := by
  have hcheck : ∀ r < 2, ¬ ∀ s ∈ (Finset.univ : Finset (Fin 2)),
      s ∈ Digraph.iterF E {0} r → s ∈ Digraph.iterF E {0} ((r + 1) % 2) := by decide
  have hR : problem.reach b = ↑(Finset.univ : Finset (Fin 2)) := by
    rw [Digraph.reach_eq_iterR, Digraph.iterR,
      Digraph.iterate_stable _ _ (K := 0) (by decide) b (Nat.zero_le b)]
    rfl
  rw [Digraph.rung_iff_finset E {0} hR (Digraph.feasible_eq_iterF E {0} feasible_zero a)
    (Digraph.feasible_eq_iterF E {0} feasible_zero (a + 1)), iterF_mod a, iterF_mod (a + 1),
    show (a + 1) % 2 = (a % 2 + 1) % 2 by omega]
  exact hcheck (a % 2) (Nat.mod_lt _ (by norm_num))

end C13

/-- Example C1.3 (2-cycle): `𝒯 = ∅`; `N_S = N_T = ∞`. -/
theorem C1_3 : C13.problem.trueRungs = ∅ ∧ C13.problem.onsetS = ⊤ ∧ C13.problem.onsetT = ⊤ := by
  have hT : C13.problem.trueRungs = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun p hp => C13.not_rung _ _ hp.2
  refine ⟨hT, onsetS_eq_top_of _ fun N _ h => ?_, onsetT_eq_top_of _ fun N _ h => ?_⟩
  · have h' := (rung_iff_shiftProp C13.problem N).2 h
    rw [hT] at h'
    exact h'
  · have h' := (rung_zero_iff_wtc C13.problem N).2 h
    rw [hT] at h'
    exact h'

/-! ### Example C1.4 (path) -/

namespace C14

/-- The edges `E = {(0,1), (1,2), (2,3)}` of example C1.4. -/
def edges : Finset (Fin 4 × Fin 4) :=
  {(0, 1), (1, 2), (2, 3)}

/-- The edge relation of example C1.4. -/
def E (x y : Fin 4) : Prop :=
  (x, y) ∈ edges

instance : DecidableRel E := fun x y => inferInstanceAs (Decidable ((x, y) ∈ edges))

/-- Example C1.4: the path `P(V, E, T)` with `V = {0,1,2,3}` and `T = {3}`. -/
abbrev problem : Problem (Fin 4) (Fin 4) :=
  Digraph.problem (Fin 4) E {3}

theorem feasible_zero : problem.feasible 0 = ↑({3} : Finset (Fin 4)) := by
  rw [Digraph.feasible_zero, Finset.coe_singleton]

theorem rung_iff (a b : ℕ) : problem.Rung a b ↔ 4 ≤ a + b :=
  Digraph.rung_iff_le_add E {3} feasible_zero (K := 4) le_rfl (by decide) (by decide)
    (by decide) a b

end C14

/-- Example C1.4 (path): `𝒯 = ↑(0,4)`; `β = (4,3,2,1,0,…)` (i.e. `β_a = 4 − a`);
`N_S = N_T = 4`. -/
theorem C1_4 :
    C14.problem.trueRungs = principalUpSet (0, 4) ∧
      (∀ a : ℕ, C14.problem.profile a = ((4 - a : ℕ) : ℕ∞)) ∧
      C14.problem.onsetS = 4 ∧ C14.problem.onsetT = 4 := by
  have hT := trueRungs_eq_principal_of C14.problem C14.rung_iff
  obtain ⟨hβ, hS, hN⟩ := profile_onsets_of_principal C14.problem (by norm_num) hT
  exact ⟨hT, hβ, by exact_mod_cast hS, by exact_mod_cast hN⟩

/-! ### Example C2.1 (E1 with `N = 2`) -/

/-- Example C2.1 (E1, `N = 2`): `Rep_1(2)` holds; `Rep_2(2)` fails; `W_2(c,(c,z)) = ∅`. -/
theorem C2_1 :
    E1.problem.Rep 2 1 ∧ ¬ E1.problem.Rep 2 2 ∧
      E1.problem.warmClass 2 2 E1.State.c ![E1.State.c, E1.State.z] = ∅ := by
  obtain ⟨hS, hT⟩ := E1.onsets
  refine ⟨(rep_one_iff E1.problem 2).2 ((shiftProp_iff_onsetS_le E1.problem 2).2 ?_),
    fun h => ?_, ?_⟩
  · rw [hS]
    exact_mod_cast le_rfl
  · have h2 := (wtc_iff_onsetT_le E1.problem 2 (by norm_num)).1 ((rep_full_iff E1.problem 2).1 h)
    rw [hT] at h2
    exact absurd h2 (by simp)
  · refine Set.eq_empty_iff_forall_notMem.2 fun q ⟨hq, hw⟩ => ?_
    have h0 := hw 0 (by norm_num) (by norm_num)
    change q 0 = E1.State.z at h0
    obtain ⟨-, h1, h2⟩ := hq
    have h1' : E1.E (q 0) (Fin.tail q 0) := h1
    have h2' : Fin.tail q 0 = E1.State.z := h2
    rw [h0, h2'] at h1'
    exact absurd h1' (by decide)

/-! ### Example C3.2 (Example 1, Theorem 3.6) -/

/-- Example C3.2 (Example 1): `f(−1,0) = −1`; `f(−1,1/4) = −9/16`; `f(−9/16,1/4) = −289/65536`;
`f(−289/65536,(17/256)⁴) = 0`; `X_1 = [−1/2, 1/2]` for `P[[0,1]]`. -/
theorem C3_2 :
    Example1.problem.f (-1) 0 = -1 ∧ Example1.problem.f (-1) (1 / 4) = -9 / 16 ∧
      Example1.problem.f (-9 / 16) (1 / 4) = -289 / 65536 ∧
      Example1.problem.f (-289 / 65536) ((17 / 256) ^ 4) = 0 ∧
      (Example1.problem.withTerminal (Set.Icc 0 1)).feasible 1 = Set.Icc (-1 / 2) (1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show -((-1 : ℝ) ^ 2 - 0) ^ 2 = -1
    norm_num
  · show -((-1 : ℝ) ^ 2 - 1 / 4) ^ 2 = -9 / 16
    norm_num
  · show -((-9 / 16 : ℝ) ^ 2 - 1 / 4) ^ 2 = -289 / 65536
    norm_num
  · show -((-289 / 65536 : ℝ) ^ 2 - (17 / 256) ^ 4) ^ 2 = 0
    norm_num
  · rw [Example1.feasible_eq 1 le_rfl, Example1.q_one, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    congr 1
    norm_num

/-! ### Examples C5.1–C5.3 (Theorem 5) -/

/-- Example C5.1: `N^r_S(C_1) = 2`, `N^r_S(C_2) = 4`, `N^r_S(C_3) = 8`. -/
theorem C5_1 :
    (Counter.system 1).onset = 2 ∧ (Counter.system 2).onset = 4 ∧
      (Counter.system 3).onset = 8 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(Counter.onset (k := 1)).1]; norm_num
  · rw [(Counter.onset (k := 2)).1]; norm_num
  · rw [(Counter.onset (k := 3)).1]; norm_num

/-- Example C5.2: `N^r_S(W_2) = 2`, `N^r_S(W_3) = 5`, `N^r_S(W_4) = 10`, `N^r_S(W_5) = 17`. -/
theorem C5_2 :
    (Wielandt.system 2 le_rfl).onset = 2 ∧ (Wielandt.system 3 (by norm_num)).onset = 5 ∧
      (Wielandt.system 4 (by norm_num)).onset = 10 ∧
      (Wielandt.system 5 (by norm_num)).onset = 17 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Wielandt.onset]; norm_num
  · rw [Wielandt.onset]; norm_num
  · rw [Wielandt.onset]; norm_num
  · rw [Wielandt.onset]; norm_num

namespace C53

/-- Example C5.3: the nominal 2-cycle `0 → 1 → 0` with `X_f = {0}`. -/
def system : FinRobust (Fin 2) where
  succ i := {{if i = 0 then 1 else 0}}
  ne i S hS := by
    rw [Finset.mem_singleton] at hS
    rw [hS]
    exact Finset.singleton_nonempty _
  Xf := {0}

theorem feas_add_two (N : ℕ) : system.feas (N + 2) = system.feas N := by
  show system.cpre^[N + 2] system.Xf = system.cpre^[N] system.Xf
  rw [Function.iterate_add_apply, show system.cpre^[2] system.Xf = system.Xf by decide]

theorem feas_mod : ∀ N : ℕ, system.feas N = system.feas (N % 2)
  | 0 => rfl
  | 1 => rfl
  | N + 2 => by rw [feas_add_two, feas_mod N, Nat.add_mod_right]

end C53

/-- Example C5.3: for the nominal 2-cycle `0 → 1 → 0` with `X_f = {0}`, `RSF_N` fails for every
`N ≥ 1`. -/
theorem C5_3 : C53.system.IsNominal ∧ ∀ (N : ℕ) [NeZero N], ¬ C53.system.RSF N := by
  refine ⟨fun x S hS => ⟨_, Finset.mem_singleton.1 hS⟩, fun N _ h => ?_⟩
  have hcheck : ∀ r < 2, ¬ ∀ x, ∀ S ∈ C53.system.succ x,
      S ⊆ C53.system.feas r → S ⊆ C53.system.feas ((r + 1) % 2) := by decide
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
  refine hcheck (M % 2) (Nat.mod_lt _ (by norm_num)) fun x S hS hsub => ?_
  have h' := h x S hS
  rw [Nat.add_sub_cancel, C53.feas_mod M, C53.feas_mod (M + 1),
    show (M + 1) % 2 = (M % 2 + 1) % 2 by omega] at h'
  exact h' hsub

/-! ### Example C6.1 (ROT, Theorem 6.4) -/

/-- Example C6.1: ROT with `ε = 1/100` and `a = 1/2`, for each of the two costs: `T_c = 25`;
`1 ∈ D_ε`; `1/2 ∉ D_ε`; `SH(1,1)` holds; `SH(1,1/2)` fails. -/
theorem C6_1 (c : Rot.Cost) :
    Rot.Tc (1 / 100) (1 / 2) = 25 ∧ (1 : ℝ) ∈ Rot.D (1 / 100) ∧ (1 / 2 : ℝ) ∉ Rot.D (1 / 100) ∧
      (Rot.system (1 / 100) (1 / 2) (by norm_num) c).SH 1 1 ∧
      ¬ (Rot.system (1 / 100) (1 / 2) (by norm_num) c).SH 1 (1 / 2) := by
  have hTc : Rot.Tc (1 / 100) (1 / 2) = 25 := by
    unfold Rot.Tc
    norm_num
  refine ⟨hTc, ?_, ?_, ?_, ?_⟩
  · rw [Rot.mem_D_iff (by norm_num) (by norm_num)]
    exact ⟨1, le_rfl, by norm_num, by norm_num⟩
  · rw [Rot.mem_D_iff (by norm_num) (by norm_num)]
    rintro ⟨m, hm, -, hm2⟩
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  · simpa using Rot.sh_nat (1 / 100) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) c 1 le_rfl 1 (by simp)
  · exact (Rot.not_sh (1 / 100) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      c).2 1 (by norm_num) (by rw [hTc]; norm_num)

end MPC.Controls
