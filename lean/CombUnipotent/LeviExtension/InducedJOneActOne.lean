import CombUnipotent.LeviExtension.InducedJOneUnit
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Removing the normalization yields the identity on values. -/
theorem levi_on_values_one (S : Sections D X Y) (x : X.V) (hx : x ∈ sectionValues S) : X.act (S.levi 1) x = x := by
  simpa [normalizedOperator] using normalizedOperator_on_values_one S x hx

end BMSZ.Theory.LeviExtension
