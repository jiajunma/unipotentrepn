import Mathlib.Topology.CompactOpen
import CombUnipotent.LeviExtension.CompactModelOverlap
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedJOneOne
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Evaluation at the identity is continuous in the realization. -/
theorem levi_evaluation_continuous (S : Sections D X Y) : Continuous (sectionAtOne S) := by
  change Continuous (fun y : Y.V => S.realize y 1)
  exact (continuous_eval_const (1 : G)).comp S.realize.continuous

end BMSZ.Theory.LeviExtension
