import CombUnipotent.JInduction.JMatrixCoeff
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Translation on the right of the matrix lift. -/
theorem matrix_lift_right [Fintype H] [FiniteDimensional ℂ U] (S : Representation ℂ H U) (A : Module.End ℂ U) (x : H) : matrixLift S A * MonoidAlgebra.single x (1 : ℂ) = matrixLift S (A.comp (S x)) := by
  ext h
  rw [MonoidAlgebra.coeff_mul_single_apply, matrix_lift_coeff, matrix_lift_coeff, mul_one]
  congr 1
  rw [mul_inv_rev, inv_inv, map_mul, Module.End.mul_eq_comp]
  first
  | exact LinearMap.trace_comp_comm' ((S h⁻¹).comp A) (S x)
  | exact (LinearMap.trace_comp_comm' ((S h⁻¹).comp A) (S x)).symm
  | simpa only [Module.End.mul_eq_comp] using
      LinearMap.trace_comp_comm' ((S h⁻¹).comp A) (S x)
  | simpa only [Module.End.mul_eq_comp] using
      (LinearMap.trace_comp_comm' ((S h⁻¹).comp A) (S x)).symm

end BMSZ.Counting.JInduction
