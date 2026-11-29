import LeanMPC.LinearQuadratic
import Mathlib.Data.Matrix.Basic

/-!
# Terminal ingredients for every plant in a polytope

If a linear-quadratic design has a certificate, and the decrease form
`P - A_Kᵀ P A_K - Q - Kᵀ R K` is nonnegative for each vertex `(A i, B i)` of a polytope of
plants, with the same weights, constraints, terminal gain, terminal weight and level, then the
terminal conditions hold for every plant in the polytope, i.e. for every convex combination of
the vertices (`LQ.terminalLaw_of_vertices`).

The proof uses that the quadratic form of the terminal weight is convex (`quad_sum_le`), hence
the decrease condition at the vertices implies it for their convex combinations. The constraints
and the terminal set do not depend on the plant.

This file certifies the terminal ingredients only. Recursive feasibility under an uncertain
plant needs a robust formulation of the controller, which the library does not contain.
-/

open Matrix

noncomputable section

namespace LeanMPC

variable {n m q r : ℕ}

/-- The quadratic form of a symmetric matrix with nonnegative quadratic form is convex along
convex combinations. -/
theorem quad_sum_le {P : Matrix (Fin n) (Fin n) ℝ} (hs : Pᵀ = P) (hP : ∀ x, 0 ≤ quad P x)
    (c : Fin r → ℝ) (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1) (y : Fin r → Fin n → ℝ) :
    quad P (∑ i, c i • y i) ≤ ∑ i, c i * quad P (y i) := by
  have hlin : ∀ z : Fin n → ℝ,
      z ⬝ᵥ P *ᵥ (∑ i, c i • y i) = ∑ i, c i * (z ⬝ᵥ P *ᵥ y i) := by
    intro z
    rw [mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hq : quad P (∑ j, c j • y j) = ∑ i, c i * ((∑ j, c j • y j) ⬝ᵥ P *ᵥ y i) := hlin _
  have key : ∀ i, 0 ≤ c i * quad P (y i) - 2 * (c i * ((∑ j, c j • y j) ⬝ᵥ P *ᵥ y i))
      + c i * quad P (∑ j, c j • y j) := by
    intro i
    have h := hP (y i + (-1 : ℝ) • (∑ j, c j • y j))
    rw [quad_add_smul hs] at h
    have h' := mul_nonneg (hc i) h
    nlinarith
  have hsumnn := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => key i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum,
    ← hq] at hsumnn
  linarith

namespace LQ

variable (d : LQ n m q)

/-- The design `d` with the system matrices replaced by `A` and `B`. -/
def withPlant (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) : LQ n m q :=
  { d with A := A, B := B }

/-- A certificate of the design with another plant, from a certificate of the design and the
nonnegativity of the decrease form for the other plant. Only the decrease form depends on the
plant. -/
def Certificate.withPlant {d : LQ n m q} (c₀ : d.Certificate) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (hM : ∀ x, 0 ≤ quad (d.withPlant A B).M x) :
    (d.withPlant A B).Certificate where
  symm := c₀.symm
  posP := c₀.posP
  posQ := c₀.posQ
  posR := c₀.posR
  posM := hM
  W := c₀.W
  solve := c₀.solve
  bound := c₀.bound
  level := c₀.level

/-- If the design has a certificate and the decrease form is nonnegative for every vertex plant,
the terminal conditions hold for every plant in the polytope spanned by the vertices. -/
theorem terminalLaw_of_vertices (c₀ : d.Certificate) (A : Fin r → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin r → Matrix (Fin n) (Fin m) ℝ)
    (hM : ∀ i x, 0 ≤ quad (d.withPlant (A i) (B i)).M x) (c : Fin r → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hsum : ∑ i, c i = 1) :
    (d.withPlant (∑ i, c i • A i) (∑ i, c i • B i)).problem.TerminalLaw d.κ := by
  have cert : ∀ i, (d.withPlant (A i) (B i)).Certificate :=
    fun i => c₀.withPlant (A i) (B i) (hM i)
  obtain ⟨i₀⟩ : Nonempty (Fin r) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hsum
  have hdec : ∀ x : Fin n → ℝ, quad d.P x ≤ d.α →
      quad d.Q x + quad d.R (d.K *ᵥ x)
        + quad d.P ((∑ i, c i • A i) *ᵥ x + (∑ i, c i • B i) *ᵥ (d.K *ᵥ x)) ≤ quad d.P x := by
    intro x hx
    have hcomb : (∑ i, c i • A i) *ᵥ x + (∑ i, c i • B i) *ᵥ (d.K *ᵥ x)
        = ∑ i, c i • (A i *ᵥ x + B i *ᵥ (d.K *ᵥ x)) := by
      rw [sum_mulVec, sum_mulVec, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_mulVec, smul_mulVec, smul_add]
    have hvert : ∀ i, c i * quad d.P (A i *ᵥ x + B i *ᵥ (d.K *ᵥ x))
        ≤ c i * (quad d.P x - quad d.Q x - quad d.R (d.K *ᵥ x)) := by
      intro i
      refine mul_le_mul_of_nonneg_left ?_ (hc i)
      have h := (cert i).terminalLaw.decrease x hx
      have h' : quad d.Q x + quad d.R (d.K *ᵥ x)
          + quad d.P (A i *ᵥ x + B i *ᵥ (d.K *ᵥ x)) ≤ quad d.P x := h
      linarith
    have hsymm : d.Pᵀ = d.P := (cert i₀).symm
    have hpos : ∀ z, 0 ≤ quad d.P z := (cert i₀).posP
    have h1 := quad_sum_le hsymm hpos c hc hsum (fun i => A i *ᵥ x + B i *ᵥ (d.K *ᵥ x))
    have h2 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hvert i)
    rw [← Finset.sum_mul, hsum, one_mul] at h2
    rw [hcomb]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (cert i₀).terminalLaw.admissible x hx
  · intro x hx
    have hx' : quad d.P x ≤ d.α := hx
    have h1 := hdec x hx'
    have h2 := (cert i₀).posQ x
    have h3 := (cert i₀).posR (d.K *ᵥ x)
    show quad d.P ((∑ i, c i • A i) *ᵥ x + (∑ i, c i • B i) *ᵥ (d.K *ᵥ x)) ≤ d.α
    have h2' : 0 ≤ quad d.Q x := h2
    have h3' : 0 ≤ quad d.R (d.K *ᵥ x) := h3
    linarith
  · intro x hx
    exact hdec x hx

end LQ

end LeanMPC
