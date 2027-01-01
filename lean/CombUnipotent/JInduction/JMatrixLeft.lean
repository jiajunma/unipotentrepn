import CombUnipotent.JInduction.JMatrixCoeff
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Translation on the left of the matrix lift. -/
theorem matrix_lift_left [Fintype H] [FiniteDimensional ℂ U] (S : Representation ℂ H U) (A : Module.End ℂ U) (x : H) : MonoidAlgebra.single x (1 : ℂ) * matrixLift S A = matrixLift S ((S x).comp A) := by
  ext h
  rw [MonoidAlgebra.coeff_single_mul_apply, matrix_lift_coeff, matrix_lift_coeff, mul_inv_rev, inv_inv, map_mul, Module.End.mul_eq_comp, one_mul, LinearMap.comp_assoc]

end BMSZ.Counting.JInduction
