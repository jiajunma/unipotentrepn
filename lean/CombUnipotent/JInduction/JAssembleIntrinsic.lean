import CombUnipotent.JInduction.JMatrixCoeff
import CombUnipotent.JInduction.JAssembleTrace
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The intrinsic group algebra coefficient as a trace over the subgroup space. -/
theorem intrinsic_matrix_coefficient [Fintype G] [FiniteDimensional ℂ U] [FiniteDimensional ℂ Z] (φ : H →* G) (S : Representation ℂ G Z) (A : Representation ℂ H U) (b : Representation.IntertwiningMap (S.comp φ) A) (T : U →ₗ[ℂ] Z) (g : G) : (matrixLift S (T.comp b.toLinearMap)).coeff g = (((finrank ℂ Z : ℂ) / (Fintype.card G : ℂ)) * LinearMap.trace ℂ U ((b.toLinearMap.comp (S g⁻¹)).comp T)) := by
  rw [matrix_lift_coeff S (T.comp b.toLinearMap) g,
    ← coset_rectangular_trace φ S A b T g]

end BMSZ.Counting.JInduction
