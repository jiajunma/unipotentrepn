import Mathlib.Topology.CompactOpen
import CombUnipotent.LeviExtension.CompactModelOverlap
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedSectionJet
import CombUnipotent.LeviExtension.InducedJTwoSplit
import CombUnipotent.LeviExtension.InducedVelocityValue
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Split the normalized value slope before taking the limit. -/
theorem levi_velocity_slope (S : Sections D X Y) (p : ℝ → Q) (r : ℝ → Y.V) (w : Y.V) (t : ℝ) :
    sectionSlope (fun a => normalizedOperator S (p a) (sectionAtOne S (r a))) (sectionAtOne S w) t =
      S.realize (sectionSlope r w t) (p t).val +
        sectionSlope (fun a => normalizedOperator S (p a) (sectionAtOne S w)) (sectionAtOne S w) t := by
  rw [sectionSlope_operator (fun a => normalizedOperator S (p a))
    (fun a => sectionAtOne S (r a)) (sectionAtOne S w) t]
  have h : sectionSlope (fun a => sectionAtOne S (r a)) (sectionAtOne S w) t =
      sectionAtOne S (sectionSlope r w t) := by
    simp only [sectionSlope, map_sub, map_smul]
  rw [h, levi_velocity_value]

end BMSZ.Theory.LeviExtension
