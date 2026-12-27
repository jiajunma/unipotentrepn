import CombUnipotent.Analysis.OpenCellCompactComponentsTangent

/-! # Stationarity along the entire compact tangent space -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
namespace Component
open ContinuousLinearMap
open NormedSpace
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  (T : K →* ((W) →L[ℝ] (W))) (hT : Continuous T) (score : (W →L[ℝ] W) →L[ℝ] ℝ)


include hT in
theorem stationary [T2Space K] (hk : {k | T k = 1}.Finite)
    (V : Submodule ℝ (W →L[ℝ] W))
    (he : ∀ X ∈ V, ∀ t : ℝ, exp (t • X) ∈ Set.range T) (k : K) :
    ∃ t ∈ connectedComponent (1:K), ∀ X ∈ V, score (T (k⁻¹*t) * X) = 0 := by
  obtain ⟨t,ht,hm⟩ := maximum T hT score k
  exact ⟨t,ht,fun X hX ↦ hm X
    (OneParam.direction T V hT.isProperMap.isClosedMap hk he ⟨X,hX⟩)⟩

end Component
end Compact
end BMSZ.Analysis.OpenCell
