import Mathlib.Topology.CompactOpen
import CombUnipotent.LeviExtension.CompactModelOverlap
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedEvalContinuous
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Any continuous right inverse makes section evaluation a quotient map. -/
theorem levi_evaluation_split (S : Sections D X Y) (b : X.V → Y.V) (hb : Continuous b) (he : ∀ x, sectionAtOne S (b x) = x) : Topology.IsQuotientMap (sectionAtOne S) := by
  exact Topology.IsQuotientMap.of_inverse hb (levi_evaluation_continuous S) he

end BMSZ.Theory.LeviExtension
