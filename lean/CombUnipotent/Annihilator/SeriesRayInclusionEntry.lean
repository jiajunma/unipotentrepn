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

/-- Including a signed position preserves its absolute height. -/
theorem ray_inclusion_entry (m l : Fin n → ℕ) (y : signedSlots m) :
    rayHeight (raySize m l) (rayInclusion m l y) = signedEntry m y := by
  rfl

end BMSZ.Counting.Continuation.AV.Packet
