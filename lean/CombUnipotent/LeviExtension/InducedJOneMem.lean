import CombUnipotent.LeviExtension.InducedJOneTranslate
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- All values lie in the evaluation subspace. -/
theorem sectionValues_mem (S : Sections D X Y) (y : Y.V) (g : G) : S.realize y g ∈ sectionValues S := by
  change S.realize y g ∈ LinearMap.range (sectionAtOne S)
  exact ⟨Y.act g y, sectionAtOne_translate S y g⟩

end BMSZ.Theory.LeviExtension
