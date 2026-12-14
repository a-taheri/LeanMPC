module

public import LeanMPCTheorems.Ladder.Rungs
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Order.Basic

/-!
# Theorem 2: MPC with committed inputs

* Section 4: `MPC.Problem.Rep` (Rep_b(N), the condition of Theorem 2(a)), `MPC.Problem.warmClass`
  (W_b), `MPC.Problem.warmValue` (B_b), `MPC.Problem.IsWarmSeq` (b-warm ε-sequences).
* Theorem 2(a) `MPC.committed_iff`; (b) `MPC.warm_descent`, `MPC.warm_summable`;
  (c) `MPC.warm_exists` (with `MPC.value_bot_lt_of_nonneg`, `MPC.value_bot_lt_of_finite`);
  (d) `MPC.committed_converse`; (e) `MPC.rung_committed_mono`, `MPC.rep_one_iff`,
  `MPC.rep_full_iff`. Also `MPC.warmClass_antitone` and `MPC.warmValue_mono`.

Horizons are written `b + a`, so that a plan splits as `Fin.append p q`
with `p : Fin b → U` (the first `b` inputs) and `q : Fin a → U`.

The index condition "∀ i, i + 1 < b ⇒ v_i = u_{i+1}" is stated for plans of length `N` as
`∀ i (hib : i + 1 < b) (hiN : i + 1 < N), v_i = u_{i+1}`: the guard `i + 1 < N` only makes `u_{i+1}`
well-typed and is implied by `i + 1 < b` whenever `b ≤ N` (always the case here), see
`MPC.Problem.rep_iff_of_le` (for `Rep`) and `MPC.Problem.mem_warmClass_iff_of_le` (for `W_b`).
-/

@[expose] public section

open Filter Topology

namespace MPC

/-! ### Tuples: appending and the warm-start plan -/

theorem append_apply_of_lt {α : Type*} {m n : ℕ} (p : Fin m → α) (q : Fin n → α) {i : ℕ}
    (hi : i < m) (h : i < m + n) : Fin.append p q ⟨i, h⟩ = p ⟨i, hi⟩ :=
  Fin.append_left p q ⟨i, hi⟩

theorem append_zero {α : Type*} {c a : ℕ} (p : Fin (c + 1) → α) (q : Fin a → α) :
    Fin.append p q 0 = p 0 := by
  have h0 : (0 : Fin (c + 1 + a)) = Fin.castAdd a 0 := Fin.ext (by simp)
  rw [h0, Fin.append_left]

/-- The warm-start plan for `p : Fin (c+1) → U`: keep `p_1, …, p_c`, then play `w`. -/
def warmPlan {α : Type*} {c a : ℕ} (p : Fin (c + 1) → α) (w : Fin (a + 1) → α) :
    Fin (c + 1 + a) → α :=
  Fin.append (Fin.snoc (Fin.tail p) (w 0) : Fin (c + 1) → α) (Fin.tail w)

/-- A warm-start plan keeps the committed inputs of `Fin.append p q`. -/
theorem warmPlan_warm {α : Type*} {c a : ℕ} (p : Fin (c + 1) → α) (q : Fin a → α)
    (w : Fin (a + 1) → α) :
    ∀ (i : ℕ) (_ : i + 1 < c + 1) (hiN : i + 1 < c + 1 + a),
      warmPlan p w ⟨i, by omega⟩ = Fin.append p q ⟨i + 1, hiN⟩ := by
  intro i hib hiN
  rw [warmPlan, append_apply_of_lt _ _ (by omega : i < c + 1),
    append_apply_of_lt p q (by omega : i + 1 < c + 1)]
  exact Fin.snoc_castSucc (α := fun _ => α) (w 0) (Fin.tail p) ⟨i, by omega⟩

/-- A plan that keeps the committed inputs of `Fin.append p q` is a warm-start plan. -/
theorem exists_eq_warmPlan {α : Type*} {c a : ℕ} (p : Fin (c + 1) → α) (q : Fin a → α)
    (v : Fin (c + 1 + a) → α)
    (hv : ∀ (i : ℕ) (_ : i + 1 < c + 1) (hiN : i + 1 < c + 1 + a),
      v ⟨i, by omega⟩ = Fin.append p q ⟨i + 1, hiN⟩) :
    ∃ w : Fin (a + 1) → α, v = warmPlan p w := by
  have hinit : Fin.init (fun i : Fin (c + 1) => v (Fin.castAdd a i)) = Fin.tail p := by
    funext i
    have h := hv i (by omega) (by omega)
    rw [append_apply_of_lt p q (by omega : (i : ℕ) + 1 < c + 1)] at h
    exact h
  refine ⟨Fin.cons (v (Fin.castAdd a (Fin.last c))) (fun j => v (Fin.natAdd (c + 1) j)), ?_⟩
  rw [warmPlan, Fin.cons_zero, Fin.tail_cons, ← hinit, Fin.snoc_init_self]
  exact Fin.append_castAdd_natAdd.symm

namespace Problem

variable {X U : Type*} (P : Problem X U)

/-! ### Committed inputs -/

/-- `Rep_b(N)`, the condition of Theorem 2(a): `∀x ∀u ∈ A_N(x) ∀δ > 0 ∃v ∈ A_N(f(x,u_0))` with
`(∀i, i + 1 < b ⇒ v_i = u_{i+1})` and `J_N(f(x,u_0),v) ≤ J_N(x,u) − ℓ(x,u_0) + δ`.
`N ≥ 1` is the instance `[NeZero N]`. -/
def Rep (N b : ℕ) [NeZero N] : Prop :=
  ∀ x : X, ∀ u ∈ P.admSet N x, ∀ δ : ℝ, 0 < δ →
    ∃ v ∈ P.admSet N (P.f x (u 0)),
      (∀ (i : ℕ) (_ : i + 1 < b) (hiN : i + 1 < N), v ⟨i, by omega⟩ = u ⟨i + 1, hiN⟩) ∧
        P.cost N (P.f x (u 0)) v ≤ P.cost N x u - P.ℓ x (u 0) + δ

/-- Warm class: `W_b(x,p) = { q ∈ A_N(f(x,p_0)) : ∀i, i + 1 < b ⇒ q_i = p_{i+1} }`. -/
def warmClass (N b : ℕ) [NeZero N] (x : X) (p : Fin N → U) : Set (Fin N → U) :=
  {q | q ∈ P.admSet N (P.f x (p 0)) ∧
    ∀ (i : ℕ) (_ : i + 1 < b) (hiN : i + 1 < N), q ⟨i, by omega⟩ = p ⟨i + 1, hiN⟩}

/-- `B_b(x,p) = ⨅_{q ∈ W_b(x,p)} J_N(f(x,p_0),q) ∈ EReal`. -/
noncomputable def warmValue (N b : ℕ) [NeZero N] (x : X) (p : Fin N → U) : EReal :=
  ⨅ q ∈ P.warmClass N b x p, (P.cost N (P.f x (p 0)) q : EReal)

/-- b-warm ε-sequence, for `ε` with every `ε_k > 0`: `p_0 ∈ A_N(x_0)` and, for every `k`,
`x_{k+1} = f(x_k, p_k 0)`, `p_{k+1} ∈ W_b(x_k,p_k)` and
`J_N(x_{k+1},p_{k+1}) ≤ B_b(x_k,p_k) + ε_k`. -/
def IsWarmSeq (N b : ℕ) [NeZero N] (ε : ℕ → ℝ) (x : ℕ → X) (p : ℕ → Fin N → U) : Prop :=
  (∀ k, 0 < ε k) ∧ p 0 ∈ P.admSet N (x 0) ∧
    ∀ k, x (k + 1) = P.f (x k) (p k 0) ∧ p (k + 1) ∈ P.warmClass N b (x k) (p k) ∧
      (P.cost N (x (k + 1)) (p (k + 1)) : EReal) ≤ P.warmValue N b (x k) (p k) + ε k

/-- The guard `i + 1 < N` in the index condition is redundant when `b ≤ N`: this is the index
condition of Section 4 verbatim. -/
theorem mem_warmClass_iff_of_le {N b : ℕ} [NeZero N] (hbN : b ≤ N) (x : X) (p q : Fin N → U) :
    q ∈ P.warmClass N b x p ↔ q ∈ P.admSet N (P.f x (p 0)) ∧
      ∀ (i : ℕ) (hib : i + 1 < b), q ⟨i, by omega⟩ = p ⟨i + 1, by omega⟩ :=
  and_congr Iff.rfl ⟨fun h i hib => h i hib (by omega), fun h i hib _ => h i hib⟩

/-- The guard `i + 1 < N` in the index condition of `Rep` is redundant when `b ≤ N`: the
right-hand side is the condition of Theorem 2(a) verbatim. -/
theorem rep_iff_of_le {N b : ℕ} [NeZero N] (hbN : b ≤ N) :
    P.Rep N b ↔ ∀ x : X, ∀ u ∈ P.admSet N x, ∀ δ : ℝ, 0 < δ →
      ∃ v ∈ P.admSet N (P.f x (u 0)),
        (∀ (i : ℕ) (hib : i + 1 < b), v ⟨i, by omega⟩ = u ⟨i + 1, by omega⟩) ∧
          P.cost N (P.f x (u 0)) v ≤ P.cost N x u - P.ℓ x (u 0) + δ := by
  refine forall_congr' fun x => forall₂_congr fun u _ => forall₂_congr fun δ _ => ?_
  refine exists_congr fun v => and_congr_right fun _ => and_congr_left fun _ => ?_
  exact ⟨fun h i hib => h i hib (by omega), fun h i hib _ => h i hib⟩

/-- `Rep_b(N)` says that `B_b(x,u) ≤ J_N(x,u) − ℓ(x,u_0)` for all admissible `u`. -/
theorem rep_iff_warmValue_le (N b : ℕ) [NeZero N] :
    P.Rep N b ↔ ∀ x, ∀ u ∈ P.admSet N x,
      P.warmValue N b x u ≤ ((P.cost N x u - P.ℓ x (u 0) : ℝ) : EReal) := by
  refine forall_congr' fun x => forall₂_congr fun u _ => ?_
  rw [warmValue, biInf_le_coe_iff]
  refine forall₂_congr fun δ _ => ?_
  simp only [warmClass, Set.mem_ofPred_eq, and_assoc]

/-! ### Decomposition of the warm class (`b = c + 1`, horizon `c + 1 + a`) -/

section Decomposition

variable {c a : ℕ}

theorem warmPlan_mem_admSet_iff (x : X) (p : Fin (c + 1) → U) (hp : P.Pre (c + 1) x p)
    (w : Fin (a + 1) → U) :
    warmPlan p w ∈ P.admSet (c + 1 + a) (P.f x (p 0)) ↔
      w ∈ P.admSet (a + 1) (P.finalState (c + 1) x p) := by
  have hpre := ((P.pre_succ_iff x p).1 hp).2
  show P.Adm (c + 1 + a) (P.f x (p 0)) (warmPlan p w) ↔
    P.Adm (a + 1) (P.finalState (c + 1) x p) w
  rw [warmPlan, adm_append_iff, pre_snoc_iff, finalState_snoc, Adm]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hpre, h.1⟩, h.2⟩⟩

theorem cost_warmPlan (x : X) (p : Fin (c + 1) → U) (w : Fin (a + 1) → U) :
    P.cost (c + 1 + a) (P.f x (p 0)) (warmPlan p w) =
      P.prefixCost c (P.f x (p 0)) (Fin.tail p) + P.cost (a + 1) (P.finalState (c + 1) x p) w := by
  rw [warmPlan, cost_append_eq, prefixCost_snoc, finalState_snoc, add_assoc]
  rfl

theorem cost_append_sub (x : X) (p : Fin (c + 1) → U) (q : Fin a → U) :
    P.cost (c + 1 + a) x (Fin.append p q) - P.ℓ x (p 0) =
      P.prefixCost c (P.f x (p 0)) (Fin.tail p) + P.cost a (P.finalState (c + 1) x p) q := by
  rw [cost_append_eq, prefixCost_succ]
  ring

/-- For `u = Fin.append p q`, the warm class is the image of `A_{a+1}(φ_b(x,p))` under
`warmPlan p`. -/
theorem warmClass_append (x : X) (p : Fin (c + 1) → U) (q : Fin a → U)
    (hp : P.Pre (c + 1) x p) :
    P.warmClass (c + 1 + a) (c + 1) x (Fin.append p q) =
      warmPlan p '' P.admSet (a + 1) (P.finalState (c + 1) x p) := by
  ext v
  simp only [warmClass, Set.mem_ofPred_eq, Set.mem_image, append_zero]
  constructor
  · rintro ⟨hv, hwarm⟩
    obtain ⟨w, rfl⟩ := exists_eq_warmPlan p q v hwarm
    exact ⟨w, (P.warmPlan_mem_admSet_iff x p hp w).1 hv, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(P.warmPlan_mem_admSet_iff x p hp w).2 hw, warmPlan_warm p q w⟩

/-- `B_b(x, Fin.append p q) = C + V_{a+1}(φ_b(x,p))` with the real constant
`C = C_c(f(x,p_0), tail p)`. -/
theorem warmValue_append (x : X) (p : Fin (c + 1) → U) (q : Fin a → U)
    (hp : P.Pre (c + 1) x p) :
    P.warmValue (c + 1 + a) (c + 1) x (Fin.append p q) =
      (P.prefixCost c (P.f x (p 0)) (Fin.tail p) : EReal) +
        P.value (a + 1) (P.finalState (c + 1) x p) := by
  rw [warmValue, P.warmClass_append x p q hp, iInf_image, P.coe_add_value]
  refine iInf_congr fun w => iInf_congr fun _ => ?_
  rw [append_zero, P.cost_warmPlan, EReal.coe_add]

/-- The key comparison: `B_b(x,u) ≤ J(x,u) − ℓ(x,u_0)` iff `V_{a+1}(s) ≤ J_a(s,q)`, where
`u = Fin.append p q` and `s = φ_b(x,p)`. -/
theorem warmValue_le_iff (x : X) (p : Fin (c + 1) → U) (q : Fin a → U)
    (hp : P.Pre (c + 1) x p) :
    P.warmValue (c + 1 + a) (c + 1) x (Fin.append p q) ≤
        ((P.cost (c + 1 + a) x (Fin.append p q) - P.ℓ x (Fin.append p q 0) : ℝ) : EReal) ↔
      P.value (a + 1) (P.finalState (c + 1) x p) ≤ P.cost a (P.finalState (c + 1) x p) q := by
  rw [P.warmValue_append x p q hp, append_zero, P.cost_append_sub x p q, EReal.coe_add,
    ereal_coe_add_le_coe_add_iff]

end Decomposition

/-- The sequence generated from `(x₀, p₀)` by a step map `g`: `x_{k+1} = f(x_k, p_k 0)` and
`p_{k+1} = g k x_k p_k`. -/
def warmSeqOf {N : ℕ} [NeZero N] (g : ℕ → X → (Fin N → U) → (Fin N → U)) (x₀ : X)
    (p₀ : Fin N → U) : ℕ → X × (Fin N → U)
  | 0 => (x₀, p₀)
  | k + 1 =>
    let s := warmSeqOf g x₀ p₀ k
    (P.f s.1 (s.2 0), g k s.1 s.2)

end Problem

/-! ### Theorem 2 -/

variable {X U : Type*} (P : Problem X U)

/-- Theorem 2(a) (committed inputs): for `b ≥ 1` and `N = a + b`, `Λ(a,b) ⇔ Rep_b(N)`. -/
theorem committed_iff (a b : ℕ) [NeZero b] : P.Rung a b ↔ P.Rep (b + a) b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne b)
  rw [P.rep_iff_warmValue_le]
  constructor
  · intro hΛ x u hu
    obtain ⟨p, q, rfl⟩ : ∃ p q, u = Fin.append p q := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
    obtain ⟨hp, hq⟩ := (P.adm_append_iff x p q).1 hu
    rw [P.warmValue_le_iff x p q hp]
    exact (hΛ _ (P.finalState_mem_reach hp)).trans (P.value_le_cost hq)
  · intro hRep s hs
    obtain ⟨x, p, hp, rfl⟩ := (P.mem_reach_iff (c + 1) s).1 hs
    refine P.le_value_iff.2 fun q hq => ?_
    have hu : Fin.append p q ∈ P.admSet (c + 1 + a) x := (P.adm_append_iff x p q).2 ⟨hp, hq⟩
    exact (P.warmValue_le_iff x p q hp).1 (hRep x _ hu)

/-- Theorem 2(b) (descent): assume `Λ(a,b)`. Every b-warm ε-sequence satisfies, for all `k` and `K`,
`p_k ∈ A_N(x_k)`, `J_N(x_{k+1},p_{k+1}) ≤ J_N(x_k,p_k) − ℓ(x_k,p_k 0) + ε_k` and
`Σ_{k<K} ℓ(x_k,p_k 0) ≤ J_N(x_0,p_0) − J_N(x_K,p_K) + Σ_{k<K} ε_k`. -/
theorem warm_descent (a b : ℕ) [NeZero b] (hΛ : P.Rung a b) (ε : ℕ → ℝ) (x : ℕ → X)
    (p : ℕ → Fin (b + a) → U) (hw : P.IsWarmSeq (b + a) b ε x p) :
    (∀ k, p k ∈ P.admSet (b + a) (x k)) ∧
      (∀ k, P.cost (b + a) (x (k + 1)) (p (k + 1)) ≤
        P.cost (b + a) (x k) (p k) - P.ℓ (x k) (p k 0) + ε k) ∧
      ∀ K, ∑ k ∈ Finset.range K, P.ℓ (x k) (p k 0) ≤
        P.cost (b + a) (x 0) (p 0) - P.cost (b + a) (x K) (p K) + ∑ k ∈ Finset.range K, ε k := by
  obtain ⟨-, hp0, hstep⟩ := hw
  have hadm : ∀ k, p k ∈ P.admSet (b + a) (x k) := by
    intro k
    induction k with
    | zero => exact hp0
    | succ k _ =>
      rw [(hstep k).1]
      exact (hstep k).2.1.1
  have hB : ∀ k, P.warmValue (b + a) b (x k) (p k) ≤
      ((P.cost (b + a) (x k) (p k) - P.ℓ (x k) (p k 0) : ℝ) : EReal) := fun k =>
    (P.rep_iff_warmValue_le (b + a) b).1 ((committed_iff P a b).1 hΛ) (x k) (p k) (hadm k)
  have hdesc : ∀ k, P.cost (b + a) (x (k + 1)) (p (k + 1)) ≤
      P.cost (b + a) (x k) (p k) - P.ℓ (x k) (p k 0) + ε k := by
    intro k
    have h2 := add_le_add (hB k) (le_refl (ε k : EReal))
    rw [← EReal.coe_add] at h2
    exact EReal.coe_le_coe_iff.1 (((hstep k).2.2).trans h2)
  refine ⟨hadm, hdesc, fun K => ?_⟩
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith [hdesc K]

/-- Theorem 2(b) (convergence): assume `Λ(a,b)`, `ℓ ≥ 0`, `V_f ≥ 0` and `ε` summable. Along every
b-warm ε-sequence, `k ↦ ℓ(x_k,p_k 0)` is summable and tends to `0`, and `σ(x_k) → 0` for every
`σ : X → ℝ` with `σ ≥ 0` and `σ(x) ≤ ℓ(x,u)` for all `(x,u) ∈ Z`. -/
theorem warm_summable (a b : ℕ) [NeZero b] (hΛ : P.Rung a b) (ε : ℕ → ℝ) (x : ℕ → X)
    (p : ℕ → Fin (b + a) → U) (hw : P.IsWarmSeq (b + a) b ε x p) (hℓ : ∀ y v, 0 ≤ P.ℓ y v)
    (hVf : ∀ y, 0 ≤ P.Vf y) (hε : Summable ε) :
    Summable (fun k => P.ℓ (x k) (p k 0)) ∧ Tendsto (fun k => P.ℓ (x k) (p k 0)) atTop (𝓝 0) ∧
      ∀ σ : X → ℝ, (∀ y, 0 ≤ σ y) → (∀ y v, (y, v) ∈ P.Z → σ y ≤ P.ℓ y v) →
        Tendsto (fun k => σ (x k)) atTop (𝓝 0) := by
  obtain ⟨hadm, -, hsum⟩ := warm_descent P a b hΛ ε x p hw
  have hS : Summable fun k => P.ℓ (x k) (p k 0) := by
    refine summable_of_sum_range_le (c := P.cost (b + a) (x 0) (p 0) + ∑' k, ε k)
      (fun k => hℓ _ _) fun K => ?_
    have h1 := hsum K
    have h2 : ∑ k ∈ Finset.range K, ε k ≤ ∑' k, ε k :=
      hε.sum_le_tsum (Finset.range K) fun k _ => (hw.1 k).le
    have h3 := P.cost_nonneg hℓ hVf (b + a) (x K) (p K)
    linarith
  have hT := hS.tendsto_atTop_zero
  refine ⟨hS, hT, fun σ hσ0 hσ => ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun k => hσ0 _)
    fun k => hσ _ _ (P.fst_mem_Z_of_mem_admSet (hadm k))

/-- One step of a warm sequence: under `Λ(a,b)` and `V_{a+1} > −∞` on `R_b`, the warm value is
finite and is approached within any `e > 0`. -/
theorem exists_warm_step (a b : ℕ) [NeZero b] (hΛ : P.Rung a b)
    (hbot : ∀ s ∈ P.reach b, ⊥ < P.value (a + 1) s) (y : X) (u : Fin (b + a) → U)
    (hu : u ∈ P.admSet (b + a) y) {e : ℝ} (he : 0 < e) :
    ∃ v ∈ P.warmClass (b + a) b y u,
      (P.cost (b + a) (P.f y (u 0)) v : EReal) ≤ P.warmValue (b + a) b y u + e := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne b)
  obtain ⟨p, q, rfl⟩ : ∃ p q, u = Fin.append p q := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
  obtain ⟨hp, hq⟩ := (P.adm_append_iff y p q).1 hu
  have hs := P.finalState_mem_reach hp
  have hne_bot : P.value (a + 1) (P.finalState (c + 1) y p) ≠ ⊥ := (hbot _ hs).ne'
  have hne_top : P.value (a + 1) (P.finalState (c + 1) y p) ≠ ⊤ :=
    (((hΛ _ hs).trans (P.value_le_cost hq)).trans_lt (EReal.coe_lt_top _)).ne
  have hB : P.warmValue (c + 1 + a) (c + 1) y (Fin.append p q) =
      ((P.prefixCost c (P.f y (p 0)) (Fin.tail p) +
        (P.value (a + 1) (P.finalState (c + 1) y p)).toReal : ℝ) : EReal) := by
    rw [P.warmValue_append y p q hp, EReal.coe_add, EReal.coe_toReal hne_top hne_bot]
  have hlt : P.warmValue (c + 1 + a) (c + 1) y (Fin.append p q) <
      P.warmValue (c + 1 + a) (c + 1) y (Fin.append p q) + e := by
    rw [hB, ← EReal.coe_add]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨v, hv, hvlt⟩ := exists_lt_of_biInf_lt hlt
  exact ⟨v, hv, hvlt.le⟩

/-- Theorem 2(c) (existence): assume `Λ(a,b)` and `V_{a+1}(s) > −∞` for every `s ∈ R_b`. Then for
every `x_0`, every `p_0 ∈ A_N(x_0)` and every `ε` with all `ε_k > 0`, there is a b-warm
ε-sequence starting at `(x_0,p_0)`. -/
theorem warm_exists (a b : ℕ) [NeZero b] (hΛ : P.Rung a b)
    (hbot : ∀ s ∈ P.reach b, ⊥ < P.value (a + 1) s) (x₀ : X) (p₀ : Fin (b + a) → U)
    (hp₀ : p₀ ∈ P.admSet (b + a) x₀) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) :
    ∃ (x : ℕ → X) (p : ℕ → Fin (b + a) → U), x 0 = x₀ ∧ p 0 = p₀ ∧
      P.IsWarmSeq (b + a) b ε x p := by
  have step : ∀ (k : ℕ) (y : X) (u : Fin (b + a) → U), u ∈ P.admSet (b + a) y →
      ∃ v ∈ P.warmClass (b + a) b y u,
        (P.cost (b + a) (P.f y (u 0)) v : EReal) ≤ P.warmValue (b + a) b y u + ε k :=
    fun k y u hu => exists_warm_step P a b hΛ hbot y u hu (hε k)
  have : Nonempty (Fin (b + a) → U) := ⟨p₀⟩
  choose! g hg using step
  have hadm : ∀ k, (P.warmSeqOf g x₀ p₀ k).2 ∈ P.admSet (b + a) (P.warmSeqOf g x₀ p₀ k).1 := by
    intro k
    induction k with
    | zero => exact hp₀
    | succ k ih => exact (hg k _ _ ih).1.1
  exact ⟨fun k => (P.warmSeqOf g x₀ p₀ k).1, fun k => (P.warmSeqOf g x₀ p₀ k).2, rfl, rfl, hε,
    hp₀, fun k => ⟨rfl, (hg k _ _ (hadm k)).1, (hg k _ _ (hadm k)).2⟩⟩

/-- Theorem 2(c): the hypothesis on `V_{a+1}` holds whenever `ℓ ≥ 0` and `V_f ≥ 0`. -/
theorem value_bot_lt_of_nonneg (hℓ : ∀ y v, 0 ≤ P.ℓ y v) (hVf : ∀ y, 0 ≤ P.Vf y) (N : ℕ)
    (s : X) : ⊥ < P.value N s :=
  lt_of_lt_of_le (EReal.bot_lt_coe 0)
    (P.le_value_iff.2 fun u _ => EReal.coe_le_coe_iff.2 (P.cost_nonneg hℓ hVf N s u))

/-- Theorem 2(c): the hypothesis on `V_{a+1}` holds whenever `U` is finite. -/
theorem value_bot_lt_of_finite [Finite U] (N : ℕ) (s : X) : ⊥ < P.value N s := by
  by_cases h : (P.admSet N s).Nonempty
  · obtain ⟨u, hu, hmin⟩ := Set.exists_min_image _ (P.cost N s) (Set.toFinite _) h
    have hval : P.value N s = P.cost N s u :=
      le_antisymm (P.value_le_cost hu)
        (P.le_value_iff.2 fun v hv => EReal.coe_le_coe_iff.2 (hmin v hv))
    rw [hval]
    exact EReal.bot_lt_coe _
  · rw [P.value_eq_top_iff.2 fun h' => h ((P.mem_feasible_iff).1 h')]
    exact bot_lt_top

/-- Theorem 2(d) (converse): if `¬Λ(a,b)`, there are `x`, `p ∈ A_N(x)` and `η > 0` such that either
`W_b(x,p) = ∅`, or every `q ∈ W_b(x,p)` satisfies `J_N(f(x,p_0),q) ≥ J_N(x,p) − ℓ(x,p_0) + η`. -/
theorem committed_converse (a b : ℕ) [NeZero b] (h : ¬ P.Rung a b) :
    ∃ x, ∃ p ∈ P.admSet (b + a) x, ∃ η : ℝ, 0 < η ∧
      (P.warmClass (b + a) b x p = ∅ ∨
        ∀ q ∈ P.warmClass (b + a) b x p,
          P.cost (b + a) (P.f x (p 0)) q ≥ P.cost (b + a) x p - P.ℓ x (p 0) + η) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne b)
  simp only [Problem.Rung, not_forall, not_le, exists_prop] at h
  obtain ⟨s, hs, hlt⟩ := h
  obtain ⟨x, p, hp, rfl⟩ := (P.mem_reach_iff (c + 1) s).1 hs
  obtain ⟨q, hq, hqlt⟩ := P.exists_cost_lt_of_value_lt hlt
  have hu : Fin.append p q ∈ P.admSet (c + 1 + a) x := (P.adm_append_iff x p q).2 ⟨hp, hq⟩
  refine ⟨x, Fin.append p q, hu, ?_⟩
  rw [P.warmClass_append x p q hp, append_zero]
  by_cases htop : P.value (a + 1) (P.finalState (c + 1) x p) = ⊤
  · refine ⟨1, one_pos, Or.inl ?_⟩
    rw [Set.image_eq_empty]
    have hnot := P.value_eq_top_iff.1 htop
    rwa [Problem.mem_feasible_iff, Set.not_nonempty_iff_eq_empty] at hnot
  · have hne_bot : P.value (a + 1) (P.finalState (c + 1) x p) ≠ ⊥ := ne_bot_of_gt hqlt
    have hVr : P.value (a + 1) (P.finalState (c + 1) x p) =
        ((P.value (a + 1) (P.finalState (c + 1) x p)).toReal : EReal) :=
      (EReal.coe_toReal htop hne_bot).symm
    have hqr : P.cost a (P.finalState (c + 1) x p) q <
        (P.value (a + 1) (P.finalState (c + 1) x p)).toReal := by
      rw [hVr] at hqlt
      exact EReal.coe_lt_coe_iff.1 hqlt
    refine ⟨(P.value (a + 1) (P.finalState (c + 1) x p)).toReal -
      P.cost a (P.finalState (c + 1) x p) q, by linarith, Or.inr ?_⟩
    rintro v ⟨w, hw, rfl⟩
    have hrw : (P.value (a + 1) (P.finalState (c + 1) x p)).toReal ≤
        P.cost (a + 1) (P.finalState (c + 1) x p) w := by
      have hle := P.value_le_cost hw
      rw [hVr] at hle
      exact EReal.coe_le_coe_iff.1 hle
    have h1 := P.cost_append_sub x p q
    have h2 := P.cost_warmPlan x p w
    rw [ge_iff_le]
    linarith

/-- Warm classes shrink as `b` grows: for `1 ≤ b′ ≤ b ≤ N`,
`W_b(x,p) ⊆ W_{b′}(x,p)`. (`N ≥ 1`, needed to form `p_0`, follows from the hypotheses.) -/
theorem warmClass_antitone {N b b' : ℕ} (hb' : 1 ≤ b') (hbb' : b' ≤ b) (hbN : b ≤ N) (x : X)
    (p : Fin N → U) :
    haveI : NeZero N := ⟨by omega⟩
    P.warmClass N b x p ⊆ P.warmClass N b' x p := by
  intro q hq
  exact ⟨hq.1, fun i hib hiN => hq.2 i (by omega) hiN⟩

/-- For `1 ≤ b′ ≤ b ≤ N`, `B_{b′}(x,p) ≤ B_b(x,p)`. -/
theorem warmValue_mono {N b b' : ℕ} (hb' : 1 ≤ b') (hbb' : b' ≤ b) (hbN : b ≤ N) (x : X)
    (p : Fin N → U) :
    haveI : NeZero N := ⟨by omega⟩
    P.warmValue N b' x p ≤ P.warmValue N b x p :=
  biInf_mono fun _ hq => warmClass_antitone P hb' hbb' hbN x p hq

/-- Theorem 2(e): for `1 ≤ b′ ≤ b ≤ N`, `Λ(N−b,b) ⇒ Λ(N−b′,b′)`. -/
theorem rung_committed_mono {N b b' : ℕ} (_hb' : 1 ≤ b') (hbb' : b' ≤ b) (hbN : b ≤ N) :
    P.Rung (N - b) b → P.Rung (N - b') b' := by
  intro h
  have h1 : P.Rung (N - b) (b' + (b - b')) := by
    rwa [show b' + (b - b') = b by omega]
  have h2 := rung_shift_iter P (b - b') h1
  rwa [show N - b + (b - b') = N - b' by omega] at h2

/-- Theorem 2(e): `Rep_1(N) ⇔ S_N`. -/
theorem rep_one_iff (N : ℕ) [NeZero N] : P.Rep N 1 ↔ P.ShiftProp N := by
  constructor
  · intro h x u hu δ hδ
    obtain ⟨v, hv, -, hle⟩ := h x u hu δ hδ
    exact ⟨v, hv, hle⟩
  · intro h x u hu δ hδ
    obtain ⟨v, hv, hle⟩ := h x u hu δ hδ
    exact ⟨v, hv, fun i hib _ => absurd hib (by omega), hle⟩

/-- Theorem 2(e): `Rep_N(N) ⇔ WTC_N`. -/
theorem rep_full_iff (N : ℕ) [NeZero N] : P.Rep N N ↔ P.WTC N := by
  rw [← rung_zero_iff_wtc' P N]
  exact (committed_iff P 0 N).symm

end MPC
