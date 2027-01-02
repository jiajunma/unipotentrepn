import Mathlib.Topology.CompactOpen
import CombUnipotent.LeviExtension.CompactModelOverlap
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedSectionJet
import CombUnipotent.LeviExtension.InducedJOneIntertwine
import CombUnipotent.LeviExtension.InducedJOneTranslate
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The normalized operator on an evaluated vector is its realized section at the parabolic element. -/
theorem levi_velocity_value (S : Sections D X Y) (q : Q) (y : Y.V) :
    normalizedOperator S q (sectionAtOne S y) = S.realize y q.val := by
  rw [sectionAtOne_intertwine, sectionAtOne_translate]

end BMSZ.Theory.LeviExtension
