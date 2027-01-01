import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayAllLogs
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The placed logarithms give the exponent along the separating path. -/
theorem ray_path_log (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool) (a b : ι → ℝ) (t : ℝ) :
    (∑ z, rayBlockLog (rayArguments k e δ (axisPath a b t) z)) =
      axisLog a b (rayExponent k e δ) t := by
  simpa only [axisLog] using ray_all_logs k e δ (axisPath a b t)

end BMSZ.Counting.Continuation.AV.Packet
