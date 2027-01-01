import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayInclusionUnique
import CombUnipotent.Annihilator.SeriesRaySupportMem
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

/-- Every selected axis has a lift in its signed string. -/
theorem ray_support_lift (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l))
    (i : ↥(raySupport m l e)) :
    ∃! y : signedSlots m, rayInclusion m l y = e i.val := by
  exact ray_inclusion_unique m l ⟨e i.val, (ray_support_mem m l e i.val).mp i.property⟩

end BMSZ.Counting.Continuation.AV.Packet
