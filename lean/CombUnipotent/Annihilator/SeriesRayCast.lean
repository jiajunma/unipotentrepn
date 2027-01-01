import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRaySelect
import CombUnipotent.Annihilator.SeriesSignCube

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ τ Λ β Δ V : Type} [AddCommGroup V] [Module ℂ V]

/-- The normalized real exponential as a complex function. -/
theorem ray_cast (a b x : ι → ℝ)
    (he : (∑ i, (x i) ^ 2) = (∑ i, (a i) ^ 2)) :
    Tendsto (fun t ↦ ((axisRatio a b x t : ℝ) : ℂ)) atTop
      (𝓝 (if x = a then (1 : ℂ) else 0)) := by
  by_cases h : x = a
  · simpa [h] using (ray_select a b x he).ofReal
  · simpa [h] using (ray_select a b x he).ofReal

end BMSZ.Counting.Continuation.AV.Packet
