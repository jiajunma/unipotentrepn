import CombUnipotent.JInduction.JMatrixEntries
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Each coefficient of the subgroup element. -/
theorem matrix_lift_coeff [Fintype H] [FiniteDimensional ℂ U] (S : Representation ℂ H U) (A : Module.End ℂ U) (h : H) : (matrixLift S A).coeff h = ((finrank ℂ U : ℂ) / (Fintype.card H : ℂ)) * LinearMap.trace ℂ U ((S h⁻¹).comp A) := by
  unfold matrixLift
  exact finite_single_coefficients
    (fun k : H => ((finrank ℂ U : ℂ) / (Fintype.card H : ℂ)) *
      LinearMap.trace ℂ U ((S k⁻¹).comp A)) h

end BMSZ.Counting.JInduction
