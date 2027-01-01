import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayQuadratic
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- A positive quadratic coefficient dominates every linear error. -/
theorem ray_upward
    (c d : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ t ^ 2 * c + t * d) atTop atTop := by
  have h := ray_quadratic (-c) (-d) (neg_lt_zero.mpr hc)
  apply tendsto_atTop.2
  intro r
  filter_upwards [h.eventually (eventually_le_atBot (-r))] with t ht
  linarith

end BMSZ.Counting.Continuation.AV.Packet
