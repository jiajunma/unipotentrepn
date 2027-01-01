import CombUnipotent.LeviExtension.InducedJOneOne
import CombUnipotent.LeviExtension.InducedJOneApply
import CombUnipotent.LeviExtension.InducedJOneTranslate
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Evaluation intertwines the parabolic action on section values. -/
theorem sectionAtOne_intertwine (S : Sections D X Y) (p : Q) (y : Y.V) : normalizedOperator S p (sectionAtOne S y) = sectionAtOne S (Y.act (p : G) y) := by
  calc
    normalizedOperator S p (sectionAtOne S y) =
        normalizedOperator S p (S.realize y 1) := by
      rw [sectionAtOne_apply]
    _ = S.realize y ((p : G) * 1) :=
      normalizedOperator_section S p y 1
    _ = S.realize y (p : G) := by
      rw [mul_one]
    _ = sectionAtOne S (Y.act (p : G) y) :=
      (sectionAtOne_translate S y (p : G)).symm

end BMSZ.Theory.LeviExtension
