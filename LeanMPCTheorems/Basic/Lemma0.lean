module

public import LeanMPCTheorems.Basic.Problem

/-!
# Lemma 0: splitting, Bellman, reach

* Lemma 0(a) (splitting): `MPC.Problem.adm_append_iff`, `MPC.Problem.cost_append`, with
  `Pre_k` = `MPC.Problem.Pre` and `C_k` = `MPC.Problem.prefixCost`.
* Lemma 0(b) (Bellman): `MPC.Problem.value_succ`.
* Lemma 0(c) (reach): `MPC.Problem.reach_succ_subset`, `MPC.Problem.mem_reach_iff`.

The proofs go through the explicit form of D0.2 (`MPC.Problem.adm_iff_explicit`,
`MPC.Problem.cost_eq_explicit`): prefix states are indexed by `ℕ`, which avoids casts between
`Fin (k + m)` and the lengths of the pieces.
-/

@[expose] public section

namespace MPC

/-- Adding a real constant commutes with infima in `EReal`. -/
theorem ereal_coe_add_iInf {ι : Sort*} (c : ℝ) (g : ι → EReal) :
    (c : EReal) + ⨅ i, g i = ⨅ i, ((c : EReal) + g i) := by
  have cancel : ∀ y : EReal, ((-c : ℝ) : EReal) + ((c : EReal) + y) = y := fun y => by
    rw [← add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add]
  apply le_antisymm
  · exact le_iInf fun i => add_le_add le_rfl (iInf_le g i)
  · have h : ((-c : ℝ) : EReal) + ⨅ i, ((c : EReal) + g i) ≤ ⨅ i, g i :=
      le_iInf fun i => (add_le_add le_rfl (iInf_le _ i)).trans_eq (cancel (g i))
    calc ⨅ i, ((c : EReal) + g i)
        = (c : EReal) + (((-c : ℝ) : EReal) + ⨅ i, ((c : EReal) + g i)) := by
          rw [← add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add]
      _ ≤ (c : EReal) + ⨅ i, g i := add_le_add le_rfl h

namespace Problem

variable {X U : Type*} (P : Problem X U)

/-- Lemma 0(a): `Pre_k(x,p) :⇔ ∀ i < k, (s_i,p_i) ∈ Z`, where `s` are the prefix states of `p`
at `x`. -/
def Pre (k : ℕ) (x : X) (p : Fin k → U) : Prop :=
  ∀ i : Fin k, (P.prefixState x p i, p i) ∈ P.Z

/-- Lemma 0(a): `C_k(x,p) = Σ_{i<k} ℓ(s_i,p_i)`, where `s` are the prefix states of `p` at `x`. -/
def prefixCost (k : ℕ) (x : X) (p : Fin k → U) : ℝ :=
  ∑ i : Fin k, P.ℓ (P.prefixState x p i) (p i)

/-- The explicit form of D0.2 in terms of `Pre` and `φ`. -/
theorem adm_iff_pre (N : ℕ) (x : X) (u : Fin N → U) :
    P.Adm N x u ↔ P.Pre N x u ∧ P.finalState N x u ∈ P.Xf := by
  rw [finalState_eq_prefixState]
  exact P.adm_iff_explicit N x u

/-- The explicit form of D0.2 in terms of `C` and `φ`. -/
theorem cost_eq_prefixCost (N : ℕ) (x : X) (u : Fin N → U) :
    P.cost N x u = P.prefixCost N x u + P.Vf (P.finalState N x u) := by
  rw [cost_eq_explicit, finalState_eq_prefixState, prefixCost, add_comm]

/-! ### Lemma 0(a): splitting -/

section Append

variable {k m : ℕ}

theorem prefixState_append_left (x : X) (p : Fin k → U) (q : Fin m → U) {i : ℕ} (hi : i ≤ k) :
    P.prefixState x (Fin.append p q) i = P.prefixState x p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [P.prefixState_succ_of_lt _ _ (by omega : i < k + m), ih (by omega),
      P.prefixState_succ_of_lt _ _ (by omega : i < k)]
    congr 1
    exact Fin.append_left p q ⟨i, by omega⟩

theorem prefixState_append_right (x : X) (p : Fin k → U) (q : Fin m → U) {j : ℕ}
    (hj : j ≤ m) :
    P.prefixState x (Fin.append p q) (k + j) = P.prefixState (P.prefixState x p k) q j := by
  induction j with
  | zero => exact P.prefixState_append_left x p q le_rfl
  | succ j ih =>
    rw [← add_assoc, P.prefixState_succ_of_lt _ _ (by omega : k + j < k + m), ih (by omega),
      P.prefixState_succ_of_lt _ _ (by omega : j < m)]
    congr 1
    exact Fin.append_right p q ⟨j, by omega⟩

/-- `φ_{k+m}(x, Fin.append p q) = φ_m(φ_k(x,p), q)`. -/
theorem finalState_append (x : X) (p : Fin k → U) (q : Fin m → U) :
    P.finalState (k + m) x (Fin.append p q) = P.finalState m (P.finalState k x p) q := by
  rw [finalState_eq_prefixState, finalState_eq_prefixState, finalState_eq_prefixState,
    P.prefixState_append_right x p q le_rfl]

/-- `Pre_{k+m}(x, Fin.append p q) ⇔ Pre_k(x,p) ∧ Pre_m(φ_k(x,p), q)`. -/
theorem pre_append_iff (x : X) (p : Fin k → U) (q : Fin m → U) :
    P.Pre (k + m) x (Fin.append p q) ↔ P.Pre k x p ∧ P.Pre m (P.finalState k x p) q := by
  rw [finalState_eq_prefixState]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hi := h (Fin.castAdd m i)
      rwa [Fin.val_castAdd, Fin.append_left, P.prefixState_append_left x p q i.isLt.le] at hi
    · have hj := h (Fin.natAdd k j)
      rwa [Fin.val_natAdd, Fin.append_right, P.prefixState_append_right x p q j.isLt.le] at hj
  · rintro ⟨h₁, h₂⟩ i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.val_castAdd, Fin.append_left, P.prefixState_append_left x p q i.isLt.le]
      exact h₁ i
    · rw [Fin.val_natAdd, Fin.append_right, P.prefixState_append_right x p q j.isLt.le]
      exact h₂ j

/-- `C_{k+m}(x, Fin.append p q) = C_k(x,p) + C_m(φ_k(x,p), q)`. -/
theorem prefixCost_append (x : X) (p : Fin k → U) (q : Fin m → U) :
    P.prefixCost (k + m) x (Fin.append p q) =
      P.prefixCost k x p + P.prefixCost m (P.finalState k x p) q := by
  rw [prefixCost, prefixCost, prefixCost, Fin.sum_univ_add, finalState_eq_prefixState]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_castAdd, Fin.append_left, P.prefixState_append_left x p q i.isLt.le]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_natAdd, Fin.append_right, P.prefixState_append_right x p q j.isLt.le]

/-- Lemma 0(a) (splitting, admissibility):
`Adm_{k+m}(x, Fin.append p q) ⇔ Pre_k(x,p) ∧ Adm_m(φ_k(x,p), q)`. -/
theorem adm_append_iff (x : X) (p : Fin k → U) (q : Fin m → U) :
    P.Adm (k + m) x (Fin.append p q) ↔ P.Pre k x p ∧ P.Adm m (P.finalState k x p) q := by
  rw [adm_iff_pre, adm_iff_pre, pre_append_iff, finalState_append, and_assoc]

/-- The cost splitting of Lemma 0(a) holds for every pair of plans (admissible or not):
`J_{k+m}(x, Fin.append p q) = C_k(x,p) + J_m(φ_k(x,p), q)`. -/
theorem cost_append_eq (x : X) (p : Fin k → U) (q : Fin m → U) :
    P.cost (k + m) x (Fin.append p q) = P.prefixCost k x p + P.cost m (P.finalState k x p) q := by
  rw [cost_eq_prefixCost, cost_eq_prefixCost, prefixCost_append, finalState_append, add_assoc]

/-- Lemma 0(a) (splitting, cost): in the case `Adm_{k+m}(x, Fin.append p q)`,
`J_{k+m}(x, Fin.append p q) = C_k(x,p) + J_m(φ_k(x,p), q)`.
(The identity holds without the hypothesis: `MPC.Problem.cost_append_eq`.) -/
theorem cost_append (x : X) (p : Fin k → U) (q : Fin m → U) :
    P.Adm (k + m) x (Fin.append p q) →
      P.cost (k + m) x (Fin.append p q) = P.prefixCost k x p + P.cost m (P.finalState k x p) q :=
  fun _ => P.cost_append_eq x p q

end Append

/-! ### Appending a single input at the end -/

section Snoc

variable {b : ℕ}

theorem prefixState_snoc (x : X) (p : Fin b → U) (a : U) {i : ℕ} (hi : i ≤ b) :
    P.prefixState x (Fin.snoc p a : Fin (b + 1) → U) i = P.prefixState x p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [P.prefixState_succ_of_lt _ _ (by omega : i < b + 1), ih (by omega),
      P.prefixState_succ_of_lt _ _ (by omega : i < b)]
    congr 1
    exact Fin.snoc_castSucc (α := fun _ => U) a p ⟨i, by omega⟩

/-- `φ_{b+1}(x, Fin.snoc p a) = f(φ_b(x,p), a)`. -/
theorem finalState_snoc (x : X) (p : Fin b → U) (a : U) :
    P.finalState (b + 1) x (Fin.snoc p a) = P.f (P.finalState b x p) a := by
  rw [finalState_eq_prefixState, finalState_eq_prefixState,
    P.prefixState_succ_of_lt _ _ (Nat.lt_add_one b), P.prefixState_snoc x p a le_rfl]
  congr 1
  exact Fin.snoc_last (α := fun _ => U) a p

/-- `Pre_{b+1}(x, Fin.snoc p a) ⇔ Pre_b(x,p) ∧ (φ_b(x,p), a) ∈ Z`. -/
theorem pre_snoc_iff (x : X) (p : Fin b → U) (a : U) :
    P.Pre (b + 1) x (Fin.snoc p a) ↔ P.Pre b x p ∧ (P.finalState b x p, a) ∈ P.Z := by
  rw [Pre, Fin.forall_fin_succ', finalState_eq_prefixState, Pre]
  refine and_congr (forall_congr' fun i => ?_) ?_
  · rw [Fin.val_castSucc, Fin.snoc_castSucc, P.prefixState_snoc x p a i.isLt.le]
  · rw [Fin.val_last, Fin.snoc_last, P.prefixState_snoc x p a le_rfl]

/-- `Adm_{b+1}(x, Fin.snoc p a) ⇔ Pre_b(x,p) ∧ (φ_b(x,p), a) ∈ Z ∧ f(φ_b(x,p), a) ∈ X_f`. -/
theorem adm_snoc_iff (x : X) (p : Fin b → U) (a : U) :
    P.Adm (b + 1) x (Fin.snoc p a) ↔
      P.Pre b x p ∧ (P.finalState b x p, a) ∈ P.Z ∧ P.f (P.finalState b x p) a ∈ P.Xf := by
  rw [adm_iff_pre, pre_snoc_iff, finalState_snoc, and_assoc]

/-- `C_{b+1}(x, Fin.snoc p a) = C_b(x,p) + ℓ(φ_b(x,p), a)`. -/
theorem prefixCost_snoc (x : X) (p : Fin b → U) (a : U) :
    P.prefixCost (b + 1) x (Fin.snoc p a) = P.prefixCost b x p + P.ℓ (P.finalState b x p) a := by
  rw [prefixCost, Fin.sum_univ_castSucc, prefixCost, finalState_eq_prefixState]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.val_castSucc, Fin.snoc_castSucc, P.prefixState_snoc x p a i.isLt.le]
  · rw [Fin.val_last, Fin.snoc_last, P.prefixState_snoc x p a le_rfl]

/-- `J_{b+1}(x, Fin.snoc p a) = C_b(x,p) + ℓ(φ_b(x,p), a) + V_f(f(φ_b(x,p), a))`. -/
theorem cost_snoc (x : X) (p : Fin b → U) (a : U) :
    P.cost (b + 1) x (Fin.snoc p a) =
      P.prefixCost b x p + P.ℓ (P.finalState b x p) a + P.Vf (P.f (P.finalState b x p) a) := by
  rw [cost_eq_prefixCost, prefixCost_snoc, finalState_snoc]

end Snoc

/-! ### Lemma 0(b): Bellman -/

/-- A real constant added to a value distributes over the defining infimum. -/
theorem coe_add_value (c : ℝ) (N : ℕ) (y : X) :
    (c : EReal) + P.value N y = ⨅ v ∈ P.admSet N y, ((c : EReal) + P.cost N y v) := by
  simp only [value, ereal_coe_add_iInf]

/-- Lemma 0(b) (Bellman): `V_{N+1}(x) = ⨅_{u : (x,u) ∈ Z} (ℓ(x,u) + V_N(f(x,u)))` in `EReal`. -/
theorem value_succ (N : ℕ) (x : X) :
    P.value (N + 1) x =
      ⨅ (u : U) (_ : (x, u) ∈ P.Z), ((P.ℓ x u : EReal) + P.value N (P.f x u)) := by
  apply le_antisymm
  · refine le_iInf₂ fun a ha => ?_
    rw [coe_add_value]
    refine le_iInf₂ fun v hv => ?_
    have hmem : (Fin.cons a v : Fin (N + 1) → U) ∈ P.admSet (N + 1) x := by
      rw [mem_admSet, Adm, Fin.cons_zero, Fin.tail_cons]
      exact ⟨ha, hv⟩
    calc P.value (N + 1) x ≤ P.cost (N + 1) x (Fin.cons a v) := P.value_le_cost hmem
      _ = (P.ℓ x a : EReal) + P.cost N (P.f x a) v := by
        rw [cost, Fin.cons_zero, Fin.tail_cons, EReal.coe_add]
  · refine P.le_value_iff.2 fun u hu => ?_
    rw [mem_admSet, Adm] at hu
    calc ⨅ (a : U) (_ : (x, a) ∈ P.Z), ((P.ℓ x a : EReal) + P.value N (P.f x a))
        ≤ (P.ℓ x (u 0) : EReal) + P.value N (P.f x (u 0)) := iInf₂_le (u 0) hu.1
      _ ≤ (P.ℓ x (u 0) : EReal) + P.cost N (P.f x (u 0)) (Fin.tail u) :=
          add_le_add le_rfl (P.value_le_cost hu.2)
      _ = P.cost (N + 1) x u := by rw [cost, EReal.coe_add]

/-! ### Lemma 0(c): reach -/

/-- Lemma 0(c) (reach): `R_{b+1} ⊆ R_b`. -/
theorem reach_succ_subset (b : ℕ) : P.reach (b + 1) ⊆ P.reach b := by
  induction b with
  | zero => exact Set.subset_univ _
  | succ b ih =>
    rintro y ⟨x, hx, u, hxu, rfl⟩
    exact ⟨x, ih hx, u, hxu, rfl⟩

/-- Lemma 0(c) (reach): `s ∈ R_b ⇔ ∃ x ∃ p : Fin b → U, Pre_b(x,p) ∧ φ_b(x,p) = s`. -/
theorem mem_reach_iff (b : ℕ) (s : X) :
    s ∈ P.reach b ↔ ∃ x, ∃ p : Fin b → U, P.Pre b x p ∧ P.finalState b x p = s := by
  induction b generalizing s with
  | zero => exact ⟨fun _ => ⟨s, Fin.elim0, fun i => i.elim0, rfl⟩, fun _ => Set.mem_univ s⟩
  | succ b ih =>
    constructor
    · rintro ⟨y, hy, a, hya, rfl⟩
      obtain ⟨x, p, hp, rfl⟩ := (ih y).1 hy
      exact ⟨x, Fin.snoc p a, (P.pre_snoc_iff x p a).2 ⟨hp, hya⟩, P.finalState_snoc x p a⟩
    · rintro ⟨x, p, hp, rfl⟩
      obtain ⟨p, a, rfl⟩ : ∃ (p' : Fin b → U) (a : U), p = Fin.snoc p' a :=
        ⟨Fin.init p, p (Fin.last b), (Fin.snoc_init_self p).symm⟩
      obtain ⟨hp, ha⟩ := (P.pre_snoc_iff x p a).1 hp
      exact ⟨P.finalState b x p, (ih _).2 ⟨x, p, hp, rfl⟩, a, ha, (P.finalState_snoc x p a).symm⟩

end Problem

end MPC
