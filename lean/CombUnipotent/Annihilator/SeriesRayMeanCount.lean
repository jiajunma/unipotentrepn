import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayCardinal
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

/-- Every index occurs in exactly all other positions. -/
theorem ray_mean_count (i : Fin n) : ((Finset.Ioi i).card : ℝ) + ((Finset.Iio i).card : ℝ) = (n : ℝ) - 1 := by
  rw [ray_cardinal i, Fin.card_Iio]
  ring

end BMSZ.Counting.Continuation.AV.Packet
