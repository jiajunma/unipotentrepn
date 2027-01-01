import CombUnipotent.JInduction.JCentralModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z E X : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup X] [Module ℂ X]

/-- Right multiplication gives the same matrix lift. -/
theorem mul_central_column [Fintype G] [FiniteDimensional ℂ Z]
    (S : Representation ℂ G Z) (r : MonoidAlgebra ℂ G) :
    r * centralColumn S = matrixLift S (S.asAlgebraHom r) := by
  unfold centralColumn
  have h := matrix_lift_bimodule S 1 r 1
  simp only [mul_one, map_one] at h
  first
  | exact h
  | exact h.symm

end BMSZ.Counting.JInduction
