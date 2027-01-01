import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Trace of a sum of conjugates. -/
theorem rectangularSum_trace [Fintype H] [FiniteDimensional ℂ U] (S : Representation ℂ H U) (A : Module.End ℂ U) :
    LinearMap.trace ℂ U (rectangularSum S S A) = (Fintype.card H : ℂ) * LinearMap.trace ℂ U A := by
  rw [rectangularSum, map_sum]
  simp_rw [group_conjugation_trace S A]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end BMSZ.Counting.JInduction
