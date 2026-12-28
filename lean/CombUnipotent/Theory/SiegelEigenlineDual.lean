import CombUnipotent.Theory.SiegelEigenlineSelection

/-! # The dual eigenprojection is Hermitian and orthogonal -/

noncomputable section

namespace BMSZ.Theory.SiegelEigenline
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet Matrix
open SiegelInfinitesimal SiegelPropagation

variable {m : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {X Y P : Mat m} {v w : Fin m → ℂ} {z : ℂ}

theorem dual_self (hu : Q.Jᴴ = Q.T) (v : Fin m → ℂ) :
    (Q.sharp (projector v))ᴴ = Q.sharp (projector v) := by
  rw [Q.conjugate hu,self]

theorem dual_square (Q : Form (Fin m) b) (v : Fin m → ℂ) :
    Q.sharp (projector v) * Q.sharp (projector v) = Q.sharp (projector v) := by
  rw [← Q.reverse,square]

theorem separated (h : null Q v) : Q.sharp (projector v) * projector v = 0 := by
  unfold null at h
  rw [projector,map_smul,smul_mul_assoc,mul_smul_comm,Q.value,transpose_vecMulVec,
    mul_assoc (Q.T * _),mul_vecMulVec,mul_vecMulVec,vecMulVec_mul_vecMulVec,
    h,zero_smul]
  simp

theorem separated' (hu : Q.Jᴴ = Q.T) (h : null Q v) :
    projector v * Q.sharp (projector v) = 0 := by
  have he := congrArg Matrix.conjTranspose (separated h)
  rw [conjTranspose_mul,self,dual_self hu,conjTranspose_zero] at he
  exact he

theorem adjoint_eigen (h : Pᴴ = P) (he : Y * P = z • P) :
    P * Yᴴ = star z • P := by
  have e := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,conjTranspose_smul,h] at e
  exact e

theorem dual_eigen (h : SiegelWitt.Isometry Q Y) (he : Y *ᵥ v = z • v) :
    Y * Q.sharp (projector v) = star z • Q.sharp (projector v) := by
  have hy : Q.sharp Yᴴ = Y := by rw [← h.compatible,Q.square]
  rw [← hy,← Q.reverse,adjoint_eigen (self _) (eigen he),map_smul]

theorem dual_kills (h : null Q v) (hv : v ≠ 0) : Q.sharp (projector v) *ᵥ v = 0 := by
  have he := congrArg (fun A ↦ A *ᵥ v) (separated h)
  simp only [← mulVec_mulVec,fixes hv,zero_mulVec] at he
  exact he

end BMSZ.Theory.SiegelEigenline
