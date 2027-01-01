import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Additivity of the trace after a fixed composition. -/
theorem matrix_lift_trace_sum [FiniteDimensional ℂ U] {ι : Type} [Fintype ι]
    (A : ι → Module.End ℂ U) (B : Module.End ℂ U) :
    LinearMap.trace ℂ U (B.comp (∑ i : ι, A i)) =
      ∑ i : ι, LinearMap.trace ℂ U (B.comp (A i)) := by
  have h : B.comp (∑ i : ι, A i) = ∑ i : ι, B.comp (A i) := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [h, map_sum]

end BMSZ.Counting.JInduction
