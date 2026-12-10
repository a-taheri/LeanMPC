module

public import LeanMPCTheorems.Robust.Policies
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Order.Basic

/-!
# Theorems 4.1–4.5: exact condition for robust (min-max) MPC

* 4.1 `MPC.Robust.rs_iff_sigma`;
* 4.2 `MPC.Robust.pointwise_imp_sigma`, `MPC.Robust.sigma_iff_pointwise_of_det`,
  `MPC.Robust.rs_iff_shiftProp_of_det` (with `P_g` = `MPC.RobustProblem.detProblem`);
* 4.3 `MPC.Robust.sigma_chain`, `MPC.Robust.rs_succ`;
* 4.4 `MPC.Robust.closedLoop_exists`, `MPC.Robust.closedLoop_bound`,
  `MPC.Robust.closedLoop_converse`;
* 4.5 `MPC.Robust.sigma_iff_rsf`.

Sequences `x_k`, `π_k ∈ Policy N x_k` are a function `x : ℕ → X` and a dependent function
`π : ∀ k, Policy N (x k)`; "they start at `x_0` and `π_0`" is the equality
`⟨x 0, π 0⟩ = ⟨x₀, π₀⟩` in `Σ y, Policy N y` (equivalently `x 0 = x₀` and `π 0 ≍ π₀`, by
`Sigma.mk.inj_iff`).
-/

@[expose] public section

open Filter Topology

universe u v w

namespace MPC

namespace RobustProblem

variable {X : Type u} {U : Type v} {W : Type w} (P : RobustProblem X U W)

/-- Theorem 4.2: the deterministic problem `P_g = (X, U, g, Z, ℓ, V_f, X_f)`. -/
def detProblem (g : X → U → X) : Problem X U where
  f := g
  Z := P.Z
  ℓ := P.ℓ
  Vf := P.Vf
  Xf := P.Xf

/-- `RS_{M+1}` with the policy written as `node u σ`, as in D4. -/
theorem rs_succ_iff (M : ℕ) :
    P.RS (M + 1) ↔ ∀ (x : X) (u : U) (hu : (x, u) ∈ P.Z)
      (σ : ∀ w, w ∈ P.Wd x u → P.Policy M (P.f x u w)),
      (Policy.node u hu σ).J < ⊤ → ∀ w ∈ P.Wd x u, ∀ δ : ℝ, 0 < δ →
        ∃ π' : P.Policy (M + 1) (P.f x u w),
          π'.J ≤ (Policy.node u hu σ).J - (P.ℓ x u : EReal) + (δ : EReal) := by
  constructor
  · intro h x u hu σ hJ w hw δ hδ
    exact h x (Policy.node u hu σ) hJ w hw δ hδ
  · intro h x π hJ w hw δ hδ
    cases π with
    | node u hu σ => exact h x u hu σ hJ w hw δ hδ

/-- A finite worst-case cost stays finite after subtracting and adding reals. -/
theorem Policy.J_sub_add_lt_top {P : RobustProblem X U W} {N : ℕ} {x : X} {π : P.Policy N x}
    (h : π.J < ⊤) (c d : ℝ) :
    π.J - (c : EReal) + (d : EReal) < ⊤ := by
  rw [← EReal.coe_toReal h.ne π.bot_lt_J.ne', ereal_coe_sub_add]
  exact EReal.coe_lt_top _

/-- Under determinism (`Succ(x,u) = {g(x,u)}`), a supremum over `W(x,u)` of a function of the
successor is its value at `g(x,u)`. -/
theorem iSup_of_det (g : X → U → X) (hg : ∀ x u, (x, u) ∈ P.Z → P.Succ x u = {g x u})
    {x : X} {u : U} (hu : (x, u) ∈ P.Z) (h : X → EReal) :
    ⨆ (w : W) (_ : w ∈ P.Wd x u), h (P.f x u w) = h (g x u) := by
  have hf : ∀ w ∈ P.Wd x u, P.f x u w = g x u := fun w hw => by
    have hmem : P.f x u w ∈ P.Succ x u := P.mem_Succ hw
    rw [hg x u hu] at hmem
    exact hmem
  calc ⨆ (w : W) (_ : w ∈ P.Wd x u), h (P.f x u w)
      = ⨆ (w : W) (_ : w ∈ P.Wd x u), h (g x u) :=
        iSup_congr fun w => iSup_congr fun hw => by rw [hf w hw]
    _ = h (g x u) := biSup_const (P.Wne x u hu)

/-- Under determinism, the robust value is the value of `P_g`. -/
theorem value_det (g : X → U → X) (hg : ∀ x u, (x, u) ∈ P.Z → P.Succ x u = {g x u}) :
    ∀ (N : ℕ) (x : X), P.value N x = (P.detProblem g).value N x := by
  intro N
  induction N with
  | zero =>
    intro x
    by_cases hx : x ∈ P.Xf
    · rw [P.value_zero_of_mem hx, Problem.value_zero_of_mem (P.detProblem g) hx]
      rfl
    · rw [P.value_zero_of_notMem hx, Problem.value_zero_of_notMem (P.detProblem g) hx]
  | succ N ih =>
    intro x
    rw [Robust.value_succ, Problem.value_succ]
    refine iInf_congr fun u => iInf_congr fun hu => ?_
    rw [P.iSup_of_det g hg hu (P.value N), ih]
    rfl

/-- Under determinism, `R^r` is the reach set `R` of `P_g`. -/
theorem Rr_det (g : X → U → X) (hg : ∀ x u, (x, u) ∈ P.Z → P.Succ x u = {g x u}) :
    P.Rr = (P.detProblem g).R := by
  ext y
  constructor
  · intro hy
    obtain ⟨⟨x, u⟩, hxu, hyS⟩ := Set.mem_iUnion₂.1 hy
    have hyS' : y ∈ P.Succ x u := hyS
    rw [hg x u hxu] at hyS'
    exact ⟨x, Set.mem_univ x, u, hxu, hyS'.symm⟩
  · rintro ⟨x, -, u, hxu, rfl⟩
    refine Set.mem_iUnion₂.2 ⟨(x, u), hxu, ?_⟩
    show g x u ∈ P.Succ x u
    rw [hg x u hxu]
    exact Set.mem_singleton _

end RobustProblem

namespace Robust

variable {X : Type u} {U : Type v} {W : Type w} (P : RobustProblem X U W)

open RobustProblem

/-- Theorem 4.1: `RS_N ⇔ Σ_N` (`N ≥ 1`). -/
theorem rs_iff_sigma (N : ℕ) [NeZero N] : P.RS N ↔ P.SigmaCond N := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
  constructor
  · intro hRS x u hu
    show ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value (M + 1) (P.f x u w) ≤
      ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value M (P.f x u w)
    refine iSup₂_le fun w₀ hw₀ => ereal_le_of_forall_real_gt fun r hr => ?_
    obtain ⟨σ, hσ⟩ := P.exists_family_lt (r := (r : EReal)) fun w hw =>
      lt_of_le_of_lt (le_iSup₂ (f := fun w (_ : w ∈ P.Wd x u) => P.value M (P.f x u w)) w hw) hr
    have hJ : (Policy.node u hu σ).J ≤ ((P.ℓ x u + r : ℝ) : EReal) := by
      rw [Policy.J_node, EReal.coe_add]
      exact add_le_add le_rfl (iSup₂_le fun w hw => (hσ w hw).le)
    have hJtop : (Policy.node u hu σ).J < ⊤ := lt_of_le_of_lt hJ (EReal.coe_lt_top _)
    refine ereal_le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨π', hπ'⟩ := hRS x (Policy.node u hu σ) hJtop w₀ hw₀ δ hδ
    calc P.value (M + 1) (P.f x u w₀) ≤ π'.J := P.value_le_J π'
      _ ≤ (Policy.node u hu σ).J - (P.ℓ x u : EReal) + (δ : EReal) := hπ'
      _ ≤ ((P.ℓ x u + r : ℝ) : EReal) - (P.ℓ x u : EReal) + (δ : EReal) :=
          ereal_sub_add_le_sub_add hJ _ _
      _ = ((r + δ : ℝ) : EReal) := by
          rw [ereal_coe_sub_add]
          congr 1
          ring
  · intro hSig x π hπ w₀ hw₀ δ hδ
    cases π with
    | node u hu σ =>
      have hSigxu : ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value (M + 1) (P.f x u w) ≤
          ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value M (P.f x u w) := hSig x u hu
      have hJ : (Policy.node u hu σ).J =
          (P.ℓ x u : EReal) + ⨆ (w : W) (hw : w ∈ P.Wd x u), (σ w hw).J := rfl
      have hS_top : ⨆ (w : W) (hw : w ∈ P.Wd x u), (σ w hw).J ≠ ⊤ := by
        intro h
        rw [hJ, h, EReal.coe_add_top] at hπ
        exact lt_irrefl _ hπ
      have hS_bot : ⨆ (w : W) (hw : w ∈ P.Wd x u), (σ w hw).J ≠ ⊥ := by
        obtain ⟨w₁, hw₁⟩ := P.Wne x u hu
        exact ne_bot_of_gt (lt_of_lt_of_le (σ w₁ hw₁).bot_lt_J
          (le_iSup₂ (f := fun w hw => (σ w hw).J) w₁ hw₁))
      set S := ⨆ (w : W) (hw : w ∈ P.Wd x u), (σ w hw).J with hS
      obtain ⟨s, hs⟩ : ∃ s : ℝ, S = (s : EReal) :=
        ⟨S.toReal, (EReal.coe_toReal hS_top hS_bot).symm⟩
      have hV : P.value (M + 1) (P.f x u w₀) < ((s + δ : ℝ) : EReal) :=
        calc P.value (M + 1) (P.f x u w₀)
            ≤ ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value (M + 1) (P.f x u w) :=
              le_iSup₂ (f := fun w (_ : w ∈ P.Wd x u) => P.value (M + 1) (P.f x u w)) w₀ hw₀
          _ ≤ ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value M (P.f x u w) := hSigxu
          _ ≤ S := iSup₂_mono fun w hw => P.value_le_J (σ w hw)
          _ = (s : EReal) := hs
          _ < ((s + δ : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
      obtain ⟨π', hπ'⟩ := iInf_lt_iff.1 hV
      refine ⟨π', hπ'.le.trans (le_of_eq ?_)⟩
      show ((s + δ : ℝ) : EReal) = (P.ℓ x u : EReal) + S - (P.ℓ x u : EReal) + (δ : EReal)
      rw [hs, ← EReal.coe_add, ereal_coe_sub_add]
      congr 1
      ring

/-- Theorem 4.2: `P_N ⇒ Σ_N`. -/
theorem pointwise_imp_sigma (N : ℕ) [NeZero N] : P.Pointwise N → P.SigmaCond N :=
  fun hP _ _ hu => iSup₂_mono fun _ hw => hP _ (P.mem_Rr hu hw)

/-- Theorem 4.2: if `Succ(x,u) = {g(x,u)}` for all `(x,u) ∈ Z`, then `Σ_N ⇔ P_N`. -/
theorem sigma_iff_pointwise_of_det (N : ℕ) [NeZero N] (g : X → U → X)
    (hg : ∀ x u, (x, u) ∈ P.Z → P.Succ x u = {g x u}) : P.SigmaCond N ↔ P.Pointwise N := by
  refine ⟨fun hSig y hy => ?_, pointwise_imp_sigma P N⟩
  obtain ⟨⟨x, u⟩, hxu, hyS⟩ := Set.mem_iUnion₂.1 hy
  have hyS' : y ∈ P.Succ x u := hyS
  rw [hg x u hxu, Set.mem_singleton_iff] at hyS'
  subst hyS'
  have h := hSig x u hxu
  rwa [P.iSup_of_det g hg hxu (P.value N), P.iSup_of_det g hg hxu (P.value (N - 1))] at h

/-- Theorem 4.2: if `Succ(x,u) = {g(x,u)}` for all `(x,u) ∈ Z`, then `RS_N ⇔ S_N(P_g)`, where
`P_g = (X, U, g, Z, ℓ, V_f, X_f)`. -/
theorem rs_iff_shiftProp_of_det (N : ℕ) [NeZero N] (g : X → U → X)
    (hg : ∀ x u, (x, u) ∈ P.Z → P.Succ x u = {g x u}) :
    P.RS N ↔ (P.detProblem g).ShiftProp N := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
  refine (rs_iff_sigma P (M + 1)).trans ((sigma_iff_pointwise_of_det P (M + 1) g hg).trans ?_)
  refine Iff.trans ?_ (rung_one_iff_shiftProp (P.detProblem g) M)
  show (∀ y ∈ P.Rr, P.value (M + 1) y ≤ P.value M y) ↔
    ∀ s ∈ (P.detProblem g).reach 1,
      (P.detProblem g).value (M + 1) s ≤ (P.detProblem g).value M s
  rw [P.Rr_det g hg]
  simp only [P.value_det g hg]
  rfl

/-- Theorem 4.3: `Σ_N ⇒ (∀x, V^r_{N+1}(x) ≤ V^r_N(x)) ⇒ Σ_{N+1}`. -/
theorem sigma_chain (N : ℕ) [NeZero N] :
    (P.SigmaCond N → ∀ x, P.value (N + 1) x ≤ P.value N x) ∧
      ((∀ x, P.value (N + 1) x ≤ P.value N x) → P.SigmaCond (N + 1)) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
  refine ⟨fun hSig x => ?_, fun h x u _ => iSup₂_mono fun w _ => h (P.f x u w)⟩
  rw [Robust.value_succ P (M + 1) x, Robust.value_succ P M x]
  exact iInf₂_mono fun u hu => add_le_add le_rfl (hSig x u hu)

/-- Theorem 4.3: `RS_N ⇒ RS_{N+1}`. -/
theorem rs_succ (N : ℕ) [NeZero N] : P.RS N → P.RS (N + 1) := fun h =>
  (rs_iff_sigma P (N + 1)).2 ((sigma_chain P N).2 ((sigma_chain P N).1 ((rs_iff_sigma P N).1 h)))

/-- Theorem 4.4(i) (closed loop, existence): assume `RS_N`. For `x_0`, `π_0 ∈ Policy N x_0` with
`J(π_0) < ⊤`, a disturbance rule `ω` and `ε` with all `ε_k > 0`, there are sequences `x_k` and
`π_k ∈ Policy N x_k` that start at `x_0` and `π_0` and satisfy, for every `k`,
`x_{k+1} = f(x_k, u_k, ω_k(x_k,u_k))` and `J(π_{k+1}) ≤ J(π_k) − ℓ(x_k,u_k) + ε_k`, where `u_k` is
the first input of `π_k`. -/
theorem closedLoop_exists (N : ℕ) [NeZero N] (hRS : P.RS N) (x₀ : X) (π₀ : P.Policy N x₀)
    (hπ₀ : π₀.J < ⊤) (ω : ℕ → X → U → W) (hω : P.IsDisturbanceRule ω) (ε : ℕ → ℝ)
    (hε : ∀ k, 0 < ε k) :
    ∃ (x : ℕ → X) (π : ∀ k, P.Policy N (x k)),
      (⟨x 0, π 0⟩ : Σ y, P.Policy N y) = ⟨x₀, π₀⟩ ∧
      ∀ k, x (k + 1) = P.f (x k) (π k).firstInput (ω k (x k) (π k).firstInput) ∧
        (π (k + 1)).J ≤ (π k).J - (P.ℓ (x k) (π k).firstInput : EReal) + (ε k : EReal) := by
  classical
  have step : ∀ (k : ℕ) (q : Σ y, P.Policy N y), q.2.J < ⊤ →
      ∃ π' : P.Policy N (P.f q.1 q.2.firstInput (ω k q.1 q.2.firstInput)),
        π'.J ≤ q.2.J - (P.ℓ q.1 q.2.firstInput : EReal) + (ε k : EReal) :=
    fun k q hq => hRS q.1 q.2 hq _ (hω k _ _ q.2.firstInput_mem) (ε k) (hε k)
  let next : ℕ → (Σ y, P.Policy N y) → (Σ y, P.Policy N y) := fun k q =>
    if h : q.2.J < ⊤ then ⟨_, Classical.choose (step k q h)⟩ else q
  let seq : ℕ → Σ y, P.Policy N y := fun k =>
    Nat.rec (motive := fun _ => Σ y, P.Policy N y) ⟨x₀, π₀⟩ (fun k q => next k q) k
  have hseq : ∀ k, seq (k + 1) = next k (seq k) := fun k => rfl
  have hfin : ∀ k, (seq k).2.J < ⊤ := by
    intro k
    induction k with
    | zero => exact hπ₀
    | succ k ih =>
      have hnext : next k (seq k) = ⟨_, Classical.choose (step k (seq k) ih)⟩ := dite_eq_left ih
      rw [hseq, hnext]
      exact lt_of_le_of_lt (Classical.choose_spec (step k (seq k) ih))
        (Policy.J_sub_add_lt_top ih _ _)
  refine ⟨fun k => (seq k).1, fun k => (seq k).2, rfl, fun k => ?_⟩
  have hnext : seq (k + 1) = ⟨_, Classical.choose (step k (seq k) (hfin k))⟩ :=
    dite_eq_left (hfin k)
  refine ⟨congrArg Sigma.fst hnext, ?_⟩
  have hJ : (seq (k + 1)).2.J = (Classical.choose (step k (seq k) (hfin k))).J :=
    congrArg (fun q : Σ y, P.Policy N y => q.2.J) hnext
  exact hJ.le.trans (Classical.choose_spec (step k (seq k) (hfin k)))

/-- Theorem 4.4(ii) (closed loop, bounds): let `ε` have all `ε_k > 0`, and let `x_k` and
`π_k ∈ Policy N x_k` be sequences with `J(π_0) < ⊤` such that, for every `k`,
`x_{k+1} = f(x_k,u_k,w_k)` for some `w_k ∈ W(x_k,u_k)`, and
`J(π_{k+1}) ≤ J(π_k) − ℓ(x_k,u_k) + ε_k`. Then for all `k` and `K`: `(x_k,u_k) ∈ Z`,
`x_k ∈ X^r_N`, and `Σ_{k<K} ℓ(x_k,u_k) ≤ J(π_0) − J(π_K) + Σ_{k<K} ε_k`; and if `ℓ ≥ 0`,
`V_f ≥ 0` and `ε` is summable, then `k ↦ ℓ(x_k,u_k)` is summable and `σ(x_k) → 0` for every
`σ ≥ 0` with `σ(x) ≤ ℓ(x,u)` on `Z`. -/
theorem closedLoop_bound (N : ℕ) [NeZero N] (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (x : ℕ → X)
    (π : ∀ k, P.Policy N (x k)) (hπ₀ : (π 0).J < ⊤)
    (hstep : ∀ k, (∃ w ∈ P.Wd (x k) (π k).firstInput, x (k + 1) = P.f (x k) (π k).firstInput w) ∧
      (π (k + 1)).J ≤ (π k).J - (P.ℓ (x k) (π k).firstInput : EReal) + (ε k : EReal)) :
    ((∀ k, (x k, (π k).firstInput) ∈ P.Z ∧ x k ∈ P.feasible N) ∧
      ∀ K, ((∑ k ∈ Finset.range K, P.ℓ (x k) (π k).firstInput : ℝ) : EReal) ≤
        (π 0).J - (π K).J + ((∑ k ∈ Finset.range K, ε k : ℝ) : EReal)) ∧
    ((∀ y v, 0 ≤ P.ℓ y v) → (∀ y, 0 ≤ P.Vf y) → Summable ε →
      Summable (fun k => P.ℓ (x k) (π k).firstInput) ∧
        ∀ σ : X → ℝ, (∀ y, 0 ≤ σ y) → (∀ y v, (y, v) ∈ P.Z → σ y ≤ P.ℓ y v) →
          Tendsto (fun k => σ (x k)) atTop (𝓝 0)) := by
  have hfin : ∀ k, (π k).J < ⊤ := by
    intro k
    induction k with
    | zero => exact hπ₀
    | succ k ih => exact lt_of_le_of_lt (hstep k).2 (Policy.J_sub_add_lt_top ih _ _)
  have hj : ∀ k, (π k).J = (((π k).J.toReal : ℝ) : EReal) := fun k =>
    (EReal.coe_toReal (hfin k).ne (π k).bot_lt_J.ne').symm
  have hdesc : ∀ k, (π (k + 1)).J.toReal ≤
      (π k).J.toReal - P.ℓ (x k) (π k).firstInput + ε k := by
    intro k
    have h := (hstep k).2
    rw [hj (k + 1), hj k, ereal_coe_sub_add] at h
    exact EReal.coe_le_coe_iff.1 h
  have hsum : ∀ K, ∑ k ∈ Finset.range K, P.ℓ (x k) (π k).firstInput ≤
      (π 0).J.toReal - (π K).J.toReal + ∑ k ∈ Finset.range K, ε k := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith [hdesc K]
  refine ⟨⟨fun k => ⟨(π k).firstInput_mem, ⟨π k⟩⟩, fun K => ?_⟩, fun hℓ hVf hεs => ?_⟩
  · rw [hj 0, hj K, ← EReal.coe_sub, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.2 (hsum K)
  · have hS : Summable fun k => P.ℓ (x k) (π k).firstInput := by
      refine summable_of_sum_range_le (c := (π 0).J.toReal + ∑' k, ε k) (fun k => hℓ _ _)
        fun K => ?_
      have h1 := hsum K
      have h2 : ∑ k ∈ Finset.range K, ε k ≤ ∑' k, ε k :=
        hεs.sum_le_tsum (Finset.range K) fun k _ => (hε k).le
      have h3 : 0 ≤ (π K).J.toReal := EReal.toReal_nonneg ((π K).J_nonneg hℓ hVf)
      linarith
    refine ⟨hS, fun σ hσ0 hσ => ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS.tendsto_atTop_zero
      (fun k => hσ0 _) fun k => hσ _ _ (π k).firstInput_mem

/-- Theorem 4.4(iii) (closed loop, converse): if `RS_N` fails, there are `x_0`,
`π_0 = node u_0 σ_0 ∈ Policy N x_0` with `J(π_0) < ⊤`, `w_0 ∈ W(x_0,u_0)` and `ε_0 > 0` such that
no `π_1 ∈ Policy N (f(x_0,u_0,w_0))` satisfies `J(π_1) ≤ J(π_0) − ℓ(x_0,u_0) + ε_0`. Here `u_0` is
the first input of `π_0`. -/
theorem closedLoop_converse (N : ℕ) [NeZero N] (h : ¬ P.RS N) :
    ∃ (x₀ : X) (π₀ : P.Policy N x₀), π₀.J < ⊤ ∧ ∃ w₀ ∈ P.Wd x₀ π₀.firstInput, ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ¬ ∃ π₁ : P.Policy N (P.f x₀ π₀.firstInput w₀),
        π₁.J ≤ π₀.J - (P.ℓ x₀ π₀.firstInput : EReal) + (ε₀ : EReal) := by
  by_contra hcon
  apply h
  intro x₀ π₀ hJ w₀ hw₀ ε₀ hε₀
  by_contra hno
  exact hcon ⟨x₀, π₀, hJ, w₀, hw₀, ε₀, hε₀, hno⟩

/-- Theorem 4.5: if `ℓ ≡ 0` and `V_f ≡ 0`, then `Σ_N ⇔ RSF_N`. -/
theorem sigma_iff_rsf (N : ℕ) [NeZero N] (hℓ : ∀ x u, P.ℓ x u = 0) (hVf : ∀ x, P.Vf x = 0) :
    P.SigmaCond N ↔ P.RSF N := by
  have hval : ∀ (M : ℕ) (y : X), y ∈ P.feasible M → P.value M y = 0 := by
    rintro M y ⟨π⟩
    exact le_antisymm ((P.value_le_J π).trans_eq (π.J_eq_zero hℓ hVf))
      (P.le_value_iff.2 fun π' => (π'.J_eq_zero hℓ hVf).ge)
  refine forall_congr' fun x => forall_congr' fun u => forall_congr' fun hu => ?_
  constructor
  · intro hle hsub y hy
    obtain ⟨w, hw, rfl⟩ := hy
    by_contra hnot
    have hrhs : ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value (N - 1) (P.f x u w) ≤ 0 :=
      iSup₂_le fun w' hw' => (hval _ _ (hsub (P.mem_Succ hw'))).le
    have htop : (⊤ : EReal) ≤ 0 :=
      calc (⊤ : EReal) = P.value N (P.f x u w) := (P.value_eq_top_of_notMem hnot).symm
        _ ≤ ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value N (P.f x u w) :=
            le_iSup₂ (f := fun w (_ : w ∈ P.Wd x u) => P.value N (P.f x u w)) w hw
        _ ≤ ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value (N - 1) (P.f x u w) := hle
        _ ≤ 0 := hrhs
    exact absurd htop (not_le.2 (EReal.coe_lt_top 0))
  · intro himp
    by_cases hsub : P.Succ x u ⊆ P.feasible (N - 1)
    · have hsubN := himp hsub
      obtain ⟨w₀, hw₀⟩ := P.Wne x u hu
      calc ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value N (P.f x u w) ≤ 0 :=
            iSup₂_le fun w hw => (hval _ _ (hsubN (P.mem_Succ hw))).le
        _ = P.value (N - 1) (P.f x u w₀) := (hval _ _ (hsub (P.mem_Succ hw₀))).symm
        _ ≤ ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value (N - 1) (P.f x u w) :=
            le_iSup₂ (f := fun w (_ : w ∈ P.Wd x u) => P.value (N - 1) (P.f x u w)) w₀ hw₀
    · obtain ⟨y, hy, hny⟩ := Set.not_subset.1 hsub
      obtain ⟨w₀, hw₀, rfl⟩ := hy
      calc ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value N (P.f x u w) ≤ ⊤ := le_top
        _ = P.value (N - 1) (P.f x u w₀) := (P.value_eq_top_of_notMem hny).symm
        _ ≤ ⨆ (w : W) (_ : w ∈ P.Wd x u), P.value (N - 1) (P.f x u w) :=
            le_iSup₂ (f := fun w (_ : w ∈ P.Wd x u) => P.value (N - 1) (P.f x u w)) w₀ hw₀

end Robust

end MPC
