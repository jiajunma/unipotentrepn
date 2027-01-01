import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayMaskMem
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
variable {n : ℕ}

/-- Every selected axis maps to a marked position. -/
theorem ray_mark_image (k : β → ℕ) (e : ι ≃ raySlots k) (σ : β → Bool) (i : ↥(rayMask k e σ)) : σ (e i.val).1 = true := by
  exact (ray_mask_mem k e σ i.val).mp i.property

end BMSZ.Counting.Continuation.AV.Packet
