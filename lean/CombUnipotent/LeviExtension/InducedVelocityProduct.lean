import Mathlib.Topology.CompactOpen
import CombUnipotent.LeviExtension.CompactModelOverlap
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedSectionJet
import CombUnipotent.LeviExtension.InducedVelocitySlope
import CombUnipotent.LeviExtension.InducedVelocityJoint
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- A single lifted velocity suffices for the normalized product jet. -/
theorem levi_velocity_product [T2Space G] [LocallyCompactSpace G] (S : Sections D X Y) (p : ℝ → Q) (h0 : p 0 = 1) (hp : ContinuousAt p 0) (r : ℝ → Y.V) (w : Y.V) (d : Y.V) (hd : sectionJet r w d) (b : X.V) (hb : sectionJet (fun t => normalizedOperator S (p t) (sectionAtOne S w)) (sectionAtOne S w) b) : sectionJet (fun t => normalizedOperator S (p t) (sectionAtOne S (r t))) (sectionAtOne S w) (sectionAtOne S d + b) := by
  unfold sectionJet at hd hb ⊢
  have hb' : Tendsto
      (sectionSlope
        (fun a => normalizedOperator S (p a) (sectionAtOne S w))
        (sectionAtOne S w))
      (𝓝[≠] (0 : ℝ)) (𝓝 b) := hb
  have hsum := (levi_velocity_joint S p h0 hp (sectionSlope r w) d hd).add hb'
  have hfun :
      sectionSlope
          (fun a => normalizedOperator S (p a) (sectionAtOne S (r a)))
          (sectionAtOne S w) =
        fun t => S.realize (sectionSlope r w t) (p t).val +
          sectionSlope
            (fun a => normalizedOperator S (p a) (sectionAtOne S w))
            (sectionAtOne S w) t := by
    funext t
    exact levi_velocity_slope S p r w t
  change Tendsto
    (sectionSlope
      (fun a => normalizedOperator S (p a) (sectionAtOne S (r a)))
      (sectionAtOne S w))
    (𝓝[≠] (0 : ℝ)) (𝓝 (sectionAtOne S d + b))
  rw [hfun]
  exact hsum

end BMSZ.Theory.LeviExtension
