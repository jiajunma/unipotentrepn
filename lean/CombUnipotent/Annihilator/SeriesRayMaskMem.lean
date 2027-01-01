import CombUnipotent.Annihilator.SeriesRayData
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

/-- Membership in the selected axis set. -/
theorem ray_mask_mem (k : β → ℕ) (e : ι ≃ raySlots k) (σ : β → Bool)
    (i : ι) : i ∈ (rayMask k e σ) ↔ σ (e i).1 = true := by simp [rayMask]

end BMSZ.Counting.Continuation.AV.Packet
