import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayGap
import CombUnipotent.Annihilator.SeriesRayLog
import CombUnipotent.Annihilator.SeriesRayQuadratic

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- Every different exponent of the same norm is negligible in the chamber. -/
theorem ray_escape
    (a b x : ι → ℝ)
    (he : (∑ i, (x i) ^ 2) = (∑ i, (a i) ^ 2))
    (hne : x ≠ a) :
    Tendsto (fun t ↦ axisLog a b x t - axisLog a b a t) atTop atBot := by
  have h := ray_quadratic (∑ i, (x i - a i) * a i) (∑ i, (x i - a i) * b i) (ray_gap a x he hne)
  simpa only [ray_log] using h

end BMSZ.Counting.Continuation.AV.Packet
