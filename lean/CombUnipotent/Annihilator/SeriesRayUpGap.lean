import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayUpward
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The difference of two ordered quadratics tends to positive infinity. -/
theorem ray_up_gap (c d u v : ℝ) (h : d < c) :
    Tendsto (fun t : ℝ ↦ 2 * (t ^ 2 * (c - d) + t * (u - v))) atTop atTop := by
  have hpos : 0 < 2 * (c - d) := by linarith
  convert ray_upward (2 * (c - d)) (2 * (u - v)) hpos using 1
  funext t
  ring

end BMSZ.Counting.Continuation.AV.Packet
