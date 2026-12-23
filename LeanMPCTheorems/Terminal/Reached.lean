module

public import LeanMPCTheorems.Ladder.Rungs

/-!
# Changing the terminal set: `P[S]` and `CL(S)`

* `MPC.Problem.withTerminal` (P[S], the problem `P` with terminal set `S`) and
  `MPC.Problem.CL` (CL(S)).

If `Nonempty (X → U)`, then CL(S) ⇔ some κ_f satisfies (2) on S for P[S]
(`MPC.cl_iff_exists_terminalLaw`). Without the hypothesis
this is false (`MPC.cl_iff_exists_terminalLaw_needs_maps`).
-/

@[expose] public section

namespace MPC

namespace Problem

variable {X U : Type*} (P : Problem X U)

/-! ### Terminal sets -/

/-- `P[S]`, the problem with terminal set `S` (and the same `f`, `Z`, `ℓ`, `V_f`). -/
def withTerminal (S : Set X) : Problem X U where
  f := P.f
  Z := P.Z
  ℓ := P.ℓ
  Vf := P.Vf
  Xf := S

/-- `CL(S) :⇔ ∀ y ∈ S ∃ v: (y,v) ∈ Z ∧ f(y,v) ∈ S ∧ ℓ(y,v) + V_f(f(y,v)) ≤ V_f(y)`. -/
def CL (S : Set X) : Prop :=
  ∀ y ∈ S, ∃ v, (y, v) ∈ P.Z ∧ P.f y v ∈ S ∧ P.ℓ y v + P.Vf (P.f y v) ≤ P.Vf y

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

end Problem

/-! ### Reached terminal states -/

variable {X U : Type*} (P : Problem X U)

/-- If some map `X → U` exists, then `CL(S)` holds iff some `κ_f` satisfies (2)
on `S` for `P[S]`. Without the hypothesis `Nonempty (X → U)`
this is false (`MPC.cl_iff_exists_terminalLaw_needs_maps`). -/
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

namespace GapExample

end GapExample

end MPC
