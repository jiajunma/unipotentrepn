import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayAtIndex
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The assigned entry of a block in its own coordinates. -/
theorem ray_entry_at (k : β → ℕ) (e : ι ≃ raySlots k) (z : β)
    (j : Fin (k z + 1)) :
    rayEntry k (e (rayIndex k e z j)) = (k z : ℝ) - 2 * (j.val : ℝ) := by
  rw [ray_at_index k e z j]
  rfl

end BMSZ.Counting.Continuation.AV.Packet
