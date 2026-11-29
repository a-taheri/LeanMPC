import LeanMPC.ClosedLoop
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Quadratic forms and exact certificates

Facts on the quadratic form `quad M x = xᵀ M x` that the linear-quadratic certificate uses.

* `quad_nonneg_of_factor`: a factorization `M = Lᵀ diag(d) L` with `d ≥ 0` certifies `quad M ≥ 0`.
  With rational `L` and `d` the factorization is an identity between rational matrices.
* `dotProduct_le_of_cert`: if `P w = g` and `α (g ⬝ w) ≤ b²` with `b ≥ 0`, then `g ⬝ x ≤ b` on the
  ellipsoid `quad P x ≤ α`. No inverse of `P` and no square root is used.
* `exists_dotProduct_gt`: if `b² < α (g ⬝ w)`, the ellipsoid contains a point with `g ⬝ x > b`,
  hence the bound of the previous statement is exact.
-/

open Matrix

noncomputable section

namespace LeanMPC

variable {n k : ℕ}

/-- The quadratic form `xᵀ M x`. -/
def quad (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := x ⬝ᵥ M *ᵥ x

theorem quad_sub (M N : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quad (M - N) x = quad M x - quad N x := by
  unfold quad
  rw [sub_mulVec, dotProduct_sub]

theorem quad_conj (L : Matrix (Fin k) (Fin n) ℝ) (M : Matrix (Fin k) (Fin k) ℝ)
    (x : Fin n → ℝ) : quad (Lᵀ * M * L) x = quad M (L *ᵥ x) := by
  unfold quad
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem quad_diagonal (d y : Fin k → ℝ) : quad (diagonal d) y = ∑ i, d i * y i ^ 2 := by
  unfold quad dotProduct
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [mulVec_diagonal]
  ring

/-- A factorization `M = Lᵀ diag(d) L` with nonnegative `d` certifies that `quad M` is
nonnegative. -/
theorem quad_nonneg_of_factor {M : Matrix (Fin n) (Fin n) ℝ} (L : Matrix (Fin k) (Fin n) ℝ)
    (d : Fin k → ℝ) (hd : ∀ i, 0 ≤ d i) (hM : M = Lᵀ * diagonal d * L) (x : Fin n → ℝ) :
    0 ≤ quad M x := by
  rw [hM, quad_conj, quad_diagonal]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hd i) (sq_nonneg _))

/-- A diagonal matrix with nonnegative entries has a nonnegative quadratic form. -/
theorem quad_diagonal_nonneg (d : Fin k → ℝ) (hd : ∀ i, 0 ≤ d i) (y : Fin k → ℝ) :
    0 ≤ quad (diagonal d) y := by
  rw [quad_diagonal]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hd i) (sq_nonneg _))

theorem dotProduct_self_nonneg' (y : Fin k → ℝ) : 0 ≤ y ⬝ᵥ y :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (y i))

theorem sq_le_dotProduct_self (y : Fin k → ℝ) (i : Fin k) : y i ^ 2 ≤ y ⬝ᵥ y := by
  have h : y i * y i ≤ ∑ j, y j * y j :=
    Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg (y j))
      (Finset.mem_univ i)
  rw [sq]
  exact h

/-- A factorization `Q - μ I = Lᵀ diag(d) L` with nonnegative `d` certifies
`μ ‖x‖² ≤ quad Q x`. -/
theorem le_quad_of_factor {Q : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} (L : Matrix (Fin k) (Fin n) ℝ)
    (d : Fin k → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hQ : Q - μ • (1 : Matrix (Fin n) (Fin n) ℝ) = Lᵀ * diagonal d * L) (x : Fin n → ℝ) :
    μ * (x ⬝ᵥ x) ≤ quad Q x := by
  have h := quad_nonneg_of_factor L d hd hQ x
  rw [quad_sub] at h
  have h1 : quad (μ • (1 : Matrix (Fin n) (Fin n) ℝ)) x = μ * (x ⬝ᵥ x) := by
    unfold quad
    rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

theorem mulVec_dotProduct_of_symm {P : Matrix (Fin n) (Fin n) ℝ} (hs : Pᵀ = P)
    (w x : Fin n → ℝ) : (P *ᵥ w) ⬝ᵥ x = w ⬝ᵥ P *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hs]

theorem quad_add_smul {P : Matrix (Fin n) (Fin n) ℝ} (hs : Pᵀ = P) (x w : Fin n → ℝ) (t : ℝ) :
    quad P (x + t • w) = quad P w * (t * t) + 2 * (w ⬝ᵥ P *ᵥ x) * t + quad P x := by
  have h1 : (P *ᵥ w) ⬝ᵥ x = w ⬝ᵥ P *ᵥ x := mulVec_dotProduct_of_symm hs w x
  have h2 : x ⬝ᵥ P *ᵥ w = w ⬝ᵥ P *ᵥ x := by rw [dotProduct_comm, h1]
  unfold quad
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, h2]
  ring

/-- The inequality `(wᵀ P x)² ≤ (wᵀ P w) (xᵀ P x)` for a symmetric `P` with nonnegative
quadratic form. -/
theorem sq_bilin_le {P : Matrix (Fin n) (Fin n) ℝ} (hs : Pᵀ = P) (hP : ∀ x, 0 ≤ quad P x)
    (w x : Fin n → ℝ) : (w ⬝ᵥ P *ᵥ x) ^ 2 ≤ quad P w * quad P x := by
  have h : ∀ t : ℝ, 0 ≤ quad P w * (t * t) + 2 * (w ⬝ᵥ P *ᵥ x) * t + quad P x := by
    intro t
    rw [← quad_add_smul hs]
    exact hP _
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith

/-- Exact inclusion certificate of an ellipsoid in a half-space. -/
theorem dotProduct_le_of_cert {P : Matrix (Fin n) (Fin n) ℝ} (hs : Pᵀ = P)
    (hP : ∀ x, 0 ≤ quad P x) {g w : Fin n → ℝ} (hw : P *ᵥ w = g) {b α : ℝ} (hb : 0 ≤ b)
    (hα : α * (g ⬝ᵥ w) ≤ b ^ 2) {x : Fin n → ℝ} (hx : quad P x ≤ α) : g ⬝ᵥ x ≤ b := by
  have h1 : g ⬝ᵥ x = w ⬝ᵥ P *ᵥ x := by
    rw [← hw]
    exact mulVec_dotProduct_of_symm hs w x
  have h2 : quad P w = g ⬝ᵥ w := by
    unfold quad
    rw [hw, dotProduct_comm]
  have h3 := sq_bilin_le hs hP w x
  have h4 : 0 ≤ g ⬝ᵥ w := h2 ▸ hP w
  rw [← h1, h2] at h3
  refine le_of_sq_le_sq ?_ hb
  calc (g ⬝ᵥ x) ^ 2 ≤ g ⬝ᵥ w * quad P x := h3
    _ ≤ g ⬝ᵥ w * α := mul_le_mul_of_nonneg_left hx h4
    _ = α * (g ⬝ᵥ w) := mul_comm _ _
    _ ≤ b ^ 2 := hα

/-- The certificate of `dotProduct_le_of_cert` is exact: beyond the certified level, the
ellipsoid contains a point that violates the half-space. -/
theorem exists_dotProduct_gt {P : Matrix (Fin n) (Fin n) ℝ} {g w : Fin n → ℝ}
    (hw : P *ᵥ w = g) {b α : ℝ} (hb : 0 < b) (hgw : 0 < g ⬝ᵥ w)
    (hα : b ^ 2 < α * (g ⬝ᵥ w)) : ∃ x : Fin n → ℝ, quad P x ≤ α ∧ b < g ⬝ᵥ x := by
  have hαpos : 0 < α := by
    by_contra hneg
    have hneg' : α ≤ 0 := not_lt.mp hneg
    nlinarith [sq_nonneg b, mul_nonneg (neg_nonneg.mpr hneg') hgw.le]
  have hD : 0 < b ^ 2 + α * (g ⬝ᵥ w) := by positivity
  refine ⟨(2 * α * b / (b ^ 2 + α * (g ⬝ᵥ w))) • w, ?_, ?_⟩
  · have hq : quad P ((2 * α * b / (b ^ 2 + α * (g ⬝ᵥ w))) • w) =
        4 * α ^ 2 * b ^ 2 * (g ⬝ᵥ w) / (b ^ 2 + α * (g ⬝ᵥ w)) ^ 2 := by
      unfold quad
      rw [mulVec_smul, hw, smul_dotProduct, dotProduct_smul, dotProduct_comm w g]
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [hq, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hαpos.le (sq_nonneg (b ^ 2 - α * (g ⬝ᵥ w)))]
  · have hg : g ⬝ᵥ ((2 * α * b / (b ^ 2 + α * (g ⬝ᵥ w))) • w) =
        2 * α * b * (g ⬝ᵥ w) / (b ^ 2 + α * (g ⬝ᵥ w)) := by
      rw [dotProduct_smul, smul_eq_mul]
      ring
    rw [hg, lt_div_iff₀ hD]
    nlinarith [mul_lt_mul_of_pos_left hα hb]

end LeanMPC
