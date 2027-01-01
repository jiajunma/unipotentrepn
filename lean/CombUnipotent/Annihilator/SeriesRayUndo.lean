import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRaySquared
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The reciprocal sign is its own inverse. -/
theorem ray_undo (s : Bool) (x : ℝ) : raySign s * (raySign s * x) = x := by
  rw [← mul_assoc, ← pow_two, ray_squared s, one_mul]

end BMSZ.Counting.Continuation.AV.Packet
