import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayMeanCount
import CombUnipotent.Annihilator.SeriesRayModes

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000
variable {n : ℕ}
set_option synthInstance.maxHeartbeats 220000

/-- Both endpoint contributions for one position. -/
theorem ray_mean_both (i : Fin (n + 1)) (v : ℝ) : ((Finset.Ioi i).card : ℝ) * v + ((Finset.Iio i).card : ℝ) * v = (n : ℝ) * v := by
  rw [← add_mul, ray_mean_count i, Nat.cast_add, Nat.cast_one]
  ring

end BMSZ.Counting.Continuation.AV.Packet
