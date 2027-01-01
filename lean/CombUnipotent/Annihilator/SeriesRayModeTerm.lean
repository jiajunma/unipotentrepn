import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayModeIndex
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

/-- The logarithm times a frequency in the two coordinate systems. -/
theorem ray_mode_term (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool) (π : rayMode k) (u : ι → ℝ) (z : β)
    (j : Fin (k z + 1)) :
    rayFrequency (π z) j * rayArguments k e δ u z j =
      rayPlaced k e δ π (rayIndex k e z j) * u (rayIndex k e z j) := by
  rw [ray_mode_index k e δ π z j]
  simp only [rayArguments]
  ring

end BMSZ.Counting.Continuation.AV.Packet
