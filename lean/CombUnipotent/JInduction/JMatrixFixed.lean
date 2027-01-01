import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- A rectangular sum is fixed under the action on maps. -/
theorem rectangularSum_fixed [Fintype H] (S : Representation ℂ H U) (P : Representation ℂ H V) (B : U →ₗ[ℂ] V) (k : H) :
    linHom S P k (rectangularSum S P B) = rectangularSum S P B := by
  simpa only [rectangularSum] using
    (full_action_sum_fixed (linHom S P) B k)

end BMSZ.Counting.JInduction
