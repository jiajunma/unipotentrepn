import CombUnipotent.LeviExtension.InducedJTwoMoving
import CombUnipotent.LeviExtension.InducedJTwoSplit
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- The product limit uses only continuity at the limiting pair. -/
theorem sectionJet_operator [IsTopologicalAddGroup V] (A : ℝ → V →ₗ[ℂ] V) (f : ℝ → V) (v u : V) (b : V) (hf : sectionJet f v u) (ha : sectionJet (fun t => A t v) v b) (hc : ContinuousAt (fun z : ℝ × V => A z.1 z.2) (0, u)) : sectionJet (fun t => A t (f t)) v (A 0 u + b) := by
  have hmov := sectionSlope_moving A f v u hf hc
  have hadd := hmov.add ha
  change Tendsto (sectionSlope (fun t => A t (f t)) v) (𝓝[≠] (0 : ℝ)) (𝓝 (A 0 u + b))
  convert hadd using 1
  funext t
  exact sectionSlope_operator A f v t

end BMSZ.Theory.LeviExtension
