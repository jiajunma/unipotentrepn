import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayPositive

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- Each designated axis eventually clears every fixed threshold. -/
theorem ray_axis (a b : ι → ℝ) (i : ι) (ha : 0 ≤ a i) (hb : 0 < b i) :
    Tendsto (fun t ↦ axisPath a b t i) atTop atTop := by
  simpa only [axisPath] using ray_positive (a i) (b i) ha hb

end BMSZ.Counting.Continuation.AV.Packet
