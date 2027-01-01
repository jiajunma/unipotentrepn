import CombUnipotent.JInduction.JMatrixCoeff
import CombUnipotent.JInduction.JMatrixAddTrace
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Finite sums of input matrices lift term by term. -/
theorem matrix_lift_sum [Fintype H] [FiniteDimensional ℂ U] (S : Representation ℂ H U) {ι : Type} [Fintype ι] (A : ι → Module.End ℂ U) : matrixLift S (∑ i : ι, A i) = ∑ i : ι, matrixLift S (A i) := by
  apply MonoidAlgebra.ext
  apply Finsupp.ext
  intro h
  rw [matrix_lift_coeff, matrix_lift_trace_sum]
  simp only [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, matrix_lift_coeff,
    Finset.mul_sum]

end BMSZ.Counting.JInduction
