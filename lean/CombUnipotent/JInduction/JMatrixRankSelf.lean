import CombUnipotent.JInduction.JMatrixRankAction
import CombUnipotent.JInduction.JMatrixAverage
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Rank-one reconstruction on the source type. -/
theorem matrix_lift_rank_self [Fintype H] [FiniteDimensional ℂ U]
    (S : Representation ℂ H U) (hS : S.IsIrreducible) (φ : U →ₗ[ℂ] ℂ) (u : U) :
    S.asAlgebraHom (matrixLift S (φ.smulRight u)) = φ.smulRight u := by
  ext v
  rw [matrix_lift_rank_action S S φ u v]
  simpa [LinearMap.smul_apply, LinearMap.id_apply, LinearMap.trace_smulRight] using
    DFunLike.congr_fun (matrix_lift_average S hS (φ.smulRight v)) u

end BMSZ.Counting.JInduction
