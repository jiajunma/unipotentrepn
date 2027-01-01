import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Action of the lifted matrix on a vector. -/
theorem matrix_lift_apply [Fintype H] [FiniteDimensional ℂ U] (S : Representation ℂ H U) (P : Representation ℂ H V) (A : Module.End ℂ U) (v : V) :
    P.asAlgebraHom (matrixLift S A) v = ((finrank ℂ U : ℂ) / (Fintype.card H : ℂ)) • (∑ h : H, (LinearMap.trace ℂ U ((S h⁻¹).comp A)) • P h v) := by
  simp only [matrixLift, map_sum, map_smul, Representation.asAlgebraHom_single_one,
    LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, mul_smul]

end BMSZ.Counting.JInduction
