import CombUnipotent.Annihilator.SeriesRayData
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

/-- The exponent at the image of an index reads its centered height. -/
theorem ray_frequency_at (π : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    rayFrequency π (π i) = ((i.val : ℝ) - (n : ℝ) / 2) := by
  rw [rayFrequency, π.symm_apply_apply]

end BMSZ.Counting.Continuation.AV.Packet
