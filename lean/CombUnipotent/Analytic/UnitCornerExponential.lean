import CombUnipotent.Analytic.CompleteMatrixNorm

/-! # Exponentials of corners and the central square test -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator
local instance {R : Type*} [NormedRing R] [CompleteSpace R] :
    @CompleteSpace (Matrix (Fin 2) (Fin 2) R)
      (Matrix.linftyOpNormedRing.toMetricSpace.toUniformSpace) :=
  BMSZ.Counting.Analytic.unit_matrix_complete

theorem unit_corner_exp {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] (t : ℂ)
    (x : R) :
    (↑(unitExp (t • unitCorner x)) : Matrix (Fin 2) (Fin 2) R) = Matrix.diagonal (fun i => if i = 0 then NormedSpace.exp (t • x) else 1) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  change NormedSpace.exp (t • unitCorner x) = _
  unfold unitCorner
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases hi : i = 0 <;> simp [Pi.coe_exp, Pi.smul_apply, hi, NormedSpace.exp_zero]

theorem unit_corner_square_test {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (u : (Matrix (Fin 2) (Fin 2) R)ˣ) (x : R) (he : (↑u : Matrix (Fin 2)
    (Fin 2) R) = Matrix.diagonal (fun i => if i = 0 then x else 1))
    (hc : u ^ 2 ∈ Subgroup.center ((Matrix (Fin 2) (Fin 2) R)ˣ)) :
    x ^ 2 = 1 := by
  have h := ((unit_adjoint_center_test (u ^ 2)).mp hc
    (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R))).eq
  rw [Units.val_pow_eq_pow_val, he, pow_two, Matrix.diagonal_mul_diagonal] at h
  have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) h
  simpa [Matrix.diagonal_mul, Matrix.mul_diagonal, pow_two] using h'

end BMSZ.Counting.Analytic
