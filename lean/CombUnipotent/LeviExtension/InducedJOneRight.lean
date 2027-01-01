import CombUnipotent.LeviExtension.InducedJOneUnit
import CombUnipotent.LeviExtension.InducedJOneMul
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The inverse parameter gives a right inverse there as well. -/
theorem normalizedOperator_on_values_right_inv (S : Sections D X Y) (p : Q) (x : X.V) (hx : x ∈ sectionValues S) : normalizedOperator S p (normalizedOperator S p⁻¹ x) = x := by
  rw [← normalizedOperator_on_values_mul S p p⁻¹ x hx]
  simpa using normalizedOperator_on_values_one S x hx

end BMSZ.Theory.LeviExtension
