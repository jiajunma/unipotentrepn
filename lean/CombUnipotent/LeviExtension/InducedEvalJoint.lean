import Mathlib.Topology.CompactOpen
import CombUnipotent.LeviExtension.CompactModelOverlap
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedEvalLift
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Quotient evaluation gives joint continuity on the full inducing space. -/
theorem levi_evaluation_joint [T2Space G] [LocallyCompactSpace G] [LocallyCompactSpace Q]
    (S : Sections D X Y) (hE : Topology.IsQuotientMap (sectionAtOne S)) :
    Continuous (fun z : Q × X.V => normalizedOperator S z.1 z.2) := by
  apply hE.continuous_lift_prod_right
  exact levi_evaluation_lift S

end BMSZ.Theory.LeviExtension
