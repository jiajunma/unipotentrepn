import CombUnipotent.JInduction.JMatrixBasis
import CombUnipotent.JInduction.JMatrixSum
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The action on any target is the sum of the actions of the lifted columns. -/
theorem matrix_lift_column_action [Fintype H] [FiniteDimensional ℂ U]
    (S : Representation ℂ H U) (P : Representation ℂ H V) {ι : Type} [Fintype ι]
    (e : Module.Basis ι ℂ U) (A : Module.End ℂ U) :
    P.asAlgebraHom (matrixLift S A) =
      ∑ i : ι, P.asAlgebraHom (matrixLift S ((e.coord i).smulRight (A (e i)))) := by
  conv_lhs =>
    rw [← matrix_lift_basis e A, matrix_lift_sum]
  rw [map_sum]

end BMSZ.Counting.JInduction
