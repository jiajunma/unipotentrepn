import CombUnipotent.AC.HomPoints
import CombUnipotent.AC.HomCompactMatrix
import CombUnipotent.AC.HomAxes
import CombUnipotent.Theory.JAMSUnitaryForms
import CombUnipotent.Analysis.IntegralFockRotate
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The two phases on an orthogonal decomposition -/

namespace BMSZ.AC.TypeA.HomNull
open BMSZ BMSZ.AC.TypeA BMSZ.AC.TypeA.HomSymbol BMSZ.AC.TypeA.HomCompact
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.Theory.Paper.JAMS.PolarPath
open Matrix Module
open scoped Classical ComplexConjugate
set_option maxHeartbeats 850000

/-- A graded projector gives a graded phase rotation. -/
theorem rotation_blocks {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) {t : Fin n → Bool} (h : Respects t P) :
  Respects t (conj c • P + c • (1 - P)) := by
  intro i j hij
  have hne : i ≠ j := fun heq => hij (congrArg t heq)
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, if_neg hne, h i j hij]
  simp

/-- The adjoint conjugates the two coefficients. -/
theorem rotation_star {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (h : Pᴴ = P) :
  (conj c • P + c • (1 - P))ᴴ = (c • P + conj c • (1 - P)) := by
  simp [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, h, Complex.star_def]

/-- The opposite phases undo one another. -/
theorem rotation_cancel {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hp : P * P = P) (hc : conj c * c = 1) :
  (c • P + conj c • (1 - P)) * (conj c • P + c • (1 - P)) = 1 := by
  have hPQ : P * (1 - P) = 0 := by
    rw [mul_sub, mul_one, hp, sub_self]
  have hQP : (1 - P) * P = 0 := by
    rw [sub_mul, one_mul, hp, sub_self]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = (1 - P) - P * (1 - P) := by
        rw [sub_mul, one_mul]
      _ = 1 - P := by rw [hPQ, sub_zero]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    hp, hPQ, hQP, hQQ, smul_zero, add_zero, zero_add,
    mul_comm c (conj c), hc, one_smul]
  noncomm_ring

/-- The inverse rotation acts by the chosen scalar on the image of B. -/
theorem rotation_image {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) {N : ℕ} (B : Matrix (Fin n) (Fin N) ℂ) (hb : P * B = B) :
  (c • P + conj c • (1 - P)) * B = c • B := by
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hb,
    sub_self, smul_zero, add_zero]

/-- The forward rotation gives the same scalar after applying A. -/
theorem rotation_kernel {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) {N : ℕ} (A : Matrix (Fin N) (Fin n) ℂ) (ha : A * P = 0) :
  A * (conj c • P + c • (1 - P)) = c • A := by
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, ha, smul_zero, sub_zero, zero_add]

end BMSZ.AC.TypeA.HomNull
