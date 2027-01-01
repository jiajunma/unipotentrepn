import CombUnipotent.LeviExtension.InducedJOneOne
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Translation obtains every section value by evaluation. -/
theorem sectionAtOne_translate (S : Sections D X Y) (y : Y.V) (g : G) : sectionAtOne S (Y.act g y) = S.realize y g := by
  rw [sectionAtOne_apply, S.translate g 1 y, one_mul]

end BMSZ.Theory.LeviExtension
