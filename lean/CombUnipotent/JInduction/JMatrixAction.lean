import CombUnipotent.JInduction.JMatrixColumn
import CombUnipotent.JInduction.JMatrixRankSelf
import CombUnipotent.JInduction.JMatrixBasis
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The subgroup element acts by the prescribed matrix on its simple type. -/
theorem matrix_lift_action [Fintype H] [FiniteDimensional ℂ U] (S : Representation ℂ H U) (hS : S.IsIrreducible) (A : Module.End ℂ U) : S.asAlgebraHom (matrixLift S A) = A := by
  classical
  rw [matrix_lift_column_action S S (Module.finBasis ℂ U) A]
  simp only [matrix_lift_rank_self S hS]
  exact matrix_lift_basis (Module.finBasis ℂ U) A

end BMSZ.Counting.JInduction
