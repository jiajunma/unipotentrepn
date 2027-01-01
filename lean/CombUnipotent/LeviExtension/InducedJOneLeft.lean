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

/-- The inverse parameter gives a left inverse on the evaluation subspace. -/
theorem normalizedOperator_on_values_inv (S : Sections D X Y) (p : Q) (x : X.V) (hx : x ∈ sectionValues S) :
    normalizedOperator S p⁻¹ (normalizedOperator S p x) = x := by
  rw [← normalizedOperator_on_values_mul S p⁻¹ p x hx, inv_mul_cancel]
  exact normalizedOperator_on_values_one S x hx

end BMSZ.Theory.LeviExtension
