import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayAtIndex
import CombUnipotent.Annihilator.SeriesRayPlacement
import CombUnipotent.Annihilator.SeriesRayMarks

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The sign bit at the assigned axis is exactly the sign of its block. -/
theorem ray_mask_entry (k : β → ℕ) (e : ι ≃ raySlots k)
    (σ : β → Bool) (z : β) (j : Fin (k z + 1)) :
    σ (e (rayIndex k e z j)).1 = σ z := by
  rw [ray_at_index k e z j]

end BMSZ.Counting.Continuation.AV.Packet
