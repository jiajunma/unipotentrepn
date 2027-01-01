import CombUnipotent.LeviExtension.InducedJOneOne
import CombUnipotent.LeviExtension.InducedJOneApply
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Identity law on the evaluation subspace. -/
theorem normalizedOperator_on_values_one (S : Sections D X Y) (x : X.V) (hx : x ∈ sectionValues S) :
    normalizedOperator S 1 x = x := by
  change x ∈ LinearMap.range (sectionAtOne S) at hx
  obtain ⟨y, hy⟩ := hx
  rw [← hy, sectionAtOne_apply]
  simpa using normalizedOperator_section S (1 : Q) y (1 : G)

end BMSZ.Theory.LeviExtension
