import CombUnipotent.Theory.JAMSDagger
import CombUnipotent.Theory.JAMSAdjointImage

/-! # Hermitian adjoints for conjugation by the whole isometry group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open scoped ComplexOrder TensorProduct InnerProductSpace

theorem trace_conjugation_adjoint {n : ℕ} (g h x y : Mat n) :
    (y * (g * x * h)ᴴ).trace = ((gᴴ * y * hᴴ) * xᴴ).trace := by
  calc
    (y * (g * x * h)ᴴ).trace = (((y * hᴴ) * xᴴ) * gᴴ).trace := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (gᴴ * ((y * hᴴ) * xᴴ)).trace := Matrix.trace_mul_comm _ _
    _ = ((gᴴ * y * hᴴ) * xᴴ).trace := by
      simp only [Matrix.mul_assoc]

theorem conjugate_transpose_inverse {n : ℕ} (g : (Mat n)ˣ) :
    g.valᴴ * g.invᴴ = 1 ∧ g.invᴴ * g.valᴴ = 1 := by
  constructor
  · rw [← Matrix.conjTranspose_mul, g.inv_val, Matrix.conjTranspose_one]
  · rw [← Matrix.conjTranspose_mul, g.val_inv, Matrix.conjTranspose_one]

theorem isometry_star_mem {f : Family} {n : ℕ} (g : f.fullGroup n) :
    (g.val.valᴴ)ᵀ * f.gram n * g.val.valᴴ = f.gram n := by
  by_cases hf : f = .linear
  · subst f
    simp [AdjointSpace.linear_gram]
  have hform : g.val.valᵀ * f.gram n * g.val.val = f.gram n := g.property
  have hct := congrArg Matrix.conjTranspose hform
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at hct
  have he : (g.val.valᵀ)ᴴ = (g.val.valᴴ)ᵀ := by
    ext i j
    rfl
  rw [he, ← Matrix.mul_assoc] at hct
  have hJ : (f.gram n)ᴴ * f.gram n = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp
      (AdjointSpace.gram_unit f hf n)
  have hprod :
      (g.val.valᴴ * (f.gram n)ᴴ) * ((g.val.valᴴ)ᵀ * f.gram n) = 1 := by
    rw [← Matrix.mul_assoc, hct, hJ]
  have hrev :
      ((g.val.valᴴ)ᵀ * f.gram n) * (g.val.valᴴ * (f.gram n)ᴴ) = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp hprod
  have h := congrArg (fun A : Mat n => A * f.gram n) hrev
  simpa only [Matrix.mul_assoc, hJ, Matrix.mul_one, Matrix.one_mul] using h

end BMSZ.Theory.Paper.JAMS.Family
