import CombUnipotent.JInduction.JMatrixFixed
import CombUnipotent.JInduction.JMatrixTrace
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The scalar on a simple representation. -/
theorem rectangularSum_ratio [Fintype H] [FiniteDimensional ℂ U] (S : Representation ℂ H U)
    (hS : S.IsIrreducible) (A : Module.End ℂ U) :
    rectangularSum S S A =
      (((Fintype.card H : ℂ) * LinearMap.trace ℂ U A) / (finrank ℂ U : ℂ)) •
        (LinearMap.id : Module.End ℂ U) := by
  exact coset_scalar_of_trace S hS (rectangularSum S S A)
    ((Fintype.card H : ℂ) * LinearMap.trace ℂ U A)
    (fun g => rectangularSum_fixed S S A g)
    (rectangularSum_trace S A)

end BMSZ.Counting.JInduction
