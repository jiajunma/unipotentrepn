import CombUnipotent.JInduction.JCentralModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z E X : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup X] [Module ℂ X]

/-- Left multiplication by the central column computes the matrix lift of the action. -/
theorem central_column_mul [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (r : MonoidAlgebra ℂ G) :
    centralColumn S * r = matrixLift S (S.asAlgebraHom r) := by
  simpa only [centralColumn, one_mul, map_one, mul_one] using
    matrix_lift_bimodule S 1 1 r

end BMSZ.Counting.JInduction
