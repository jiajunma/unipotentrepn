import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayAtIndex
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

/-- Read the assigned slope in its original block. -/
theorem ray_profile_index (k : β → ℕ) (e : ι ≃ raySlots k) (π : rayMode k) (z : β) (j : Fin (k z + 1)) : rayProfile k π (e (rayIndex k e z j)) = rayFrequency (π z) j := by rw [ray_at_index k e z j]; rfl

end BMSZ.Counting.Continuation.AV.Packet
