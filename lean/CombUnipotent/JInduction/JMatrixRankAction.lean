import CombUnipotent.JInduction.JMatrixApply
import CombUnipotent.JInduction.JMatrixRankTrace
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Action of a rank-one lift through the rectangular sum. -/
theorem matrix_lift_rank_action [Fintype H] [FiniteDimensional ℂ U] (S : Representation ℂ H U) (P : Representation ℂ H V) (φ : U →ₗ[ℂ] ℂ) (u : U) (v : V) : P.asAlgebraHom (matrixLift S (φ.smulRight u)) v = ((finrank ℂ U : ℂ) / (Fintype.card H : ℂ)) • rectangularSum S P (φ.smulRight v) u := by
  simp only [matrix_lift_apply, matrix_lift_rank_trace, rectangularSum, LinearMap.sum_apply, Representation.linHom_apply, LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul]

end BMSZ.Counting.JInduction
