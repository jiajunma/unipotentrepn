import CombUnipotent.JInduction.JMatrixColumn
import CombUnipotent.JInduction.JMatrixRankOther
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The subgroup element kills every inequivalent simple type. -/
theorem matrix_lift_inequivalent [Fintype H] [FiniteDimensional ℂ U] (S : Representation ℂ H U) (P : Representation ℂ H V) (hS : S.IsIrreducible) (hP : P.IsIrreducible) (hn : ¬ Nonempty (Representation.Equiv S P)) (A : Module.End ℂ U) : P.asAlgebraHom (matrixLift S A) = 0 := by
  rw [matrix_lift_column_action S P (Module.finBasis ℂ U) A]
  refine Finset.sum_eq_zero ?_
  intro i hi
  exact matrix_lift_rank_other S P hS hP hn _ _

end BMSZ.Counting.JInduction
