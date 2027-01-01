import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Evaluation reads the value at the identity. -/
theorem sectionAtOne_apply (S : Sections D X Y) (y : Y.V) : sectionAtOne S y = S.realize y 1 := by
  rfl

end BMSZ.Theory.LeviExtension
