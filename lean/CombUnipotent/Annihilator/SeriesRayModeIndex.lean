import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayProfileIndex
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

/-- The reciprocal multiplies the assigned frequency by its sign. -/
theorem ray_mode_index (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool) (π : rayMode k) (z : β) (j : Fin (k z + 1)) :
    rayPlaced k e δ π (rayIndex k e z j) =
      raySign (δ (rayIndex k e z j)) * rayFrequency (π z) j := by
  simp only [rayPlaced, ray_profile_index]

end BMSZ.Counting.Continuation.AV.Packet
