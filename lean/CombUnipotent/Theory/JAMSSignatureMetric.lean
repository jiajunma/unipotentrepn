import CombUnipotent.Theory.JAMSUnitaryDirections
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # The signature matrix, the Hermitian form and its infinitesimal isometries -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Opposition

theorem signature_metric_square (g : GroupLabel) :
    metric g * metric g = 1 := by
  unfold metric
  rw [Matrix.diagonal_mul_diagonal]
  change Matrix.diagonal (fun i : Axis g => Covariant.sign i * Covariant.sign i) = 1
  have h : (fun i : Axis g => Covariant.sign i * Covariant.sign i) =
      (fun _ : Axis g => (1 : ℂ)) := by
    funext i
    rcases i with i | i <;> simp [Covariant.sign]
  rw [h]
  exact Matrix.diagonal_one

theorem signature_metric_star (g : GroupLabel) :
    (metric g)ᴴ = metric g := by
  ext i j
  by_cases h : i = j
  · subst j
    simpa [metric, Matrix.diagonal_apply, Matrix.conjTranspose_apply] using
      (Signature.sign_real (g := g) i)
  · simp [metric, Matrix.diagonal_apply, Matrix.conjTranspose_apply, h, Ne.symm h]

theorem signature_pairing {g : GroupLabel} (v w : V g) :
    Q g v w = star w ⬝ᵥ (metric g *ᵥ v) := by
  classical
  unfold Q dotProduct metric
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_diagonal]
  change sign i * v i * star (w i) = star (w i) * (sign i * v i)
  ring

theorem skew_real_smul {g : GroupLabel} {A : Sq g} (hA : formSkew g A) (t : ℝ) :
    formSkew g (t • A) := by
  unfold formSkew at hA ⊢
  calc
    metric g * (t • A) = t • (metric g * A) := by rw [Matrix.mul_smul]
    _ = t • ((-Aᴴ) * metric g) := by rw [hA]
    _ = _ := by
      rw [Matrix.conjTranspose_smul, star_trivial]
      rw [← Matrix.smul_mul, smul_neg]

theorem signature_adjoint_add {g : GroupLabel} (A B : Sq g) :
    formAdjoint g (A + B) = formAdjoint g A + formAdjoint g B := by
  simp [formAdjoint, Matrix.conjTranspose_add, mul_add, add_mul]

theorem skew_exp_metric {g : GroupLabel} {A : Sq g} (hA : formSkew g A) :
    (NormedSpace.exp A)ᴴ * metric g * NormedSpace.exp A = metric g := by
  letI : NormedAlgebra ℚ (Sq g) := NormedAlgebra.restrictScalars ℚ ℂ (Sq g)
  have h : SemiconjBy (metric g) A (-Aᴴ) := hA
  have he := h.exp_neg_mul_mul_exp_eq_self
  rw [neg_neg] at he
  rw [← Matrix.exp_conjTranspose A]
  exact he

theorem signature_adjoint_smul {g : GroupLabel} (c : ℂ) (A : Sq g) :
    formAdjoint g (c • A) = conj c • formAdjoint g A := by
  simp only [formAdjoint, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul] <;> rfl

end BMSZ.Theory.Paper.JAMS.Family
