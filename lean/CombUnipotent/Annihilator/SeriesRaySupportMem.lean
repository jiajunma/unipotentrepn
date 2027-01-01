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

/-- The sign mask reads the label of the assigned block. -/
theorem ray_support_mem (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l)) (i : ι) :
    i ∈ raySupport m l e ↔ rayMark m l (e i).1 = true := by
  exact ray_mask_mem (raySize m l) e (rayMark m l) i

end BMSZ.Counting.Continuation.AV.Packet
