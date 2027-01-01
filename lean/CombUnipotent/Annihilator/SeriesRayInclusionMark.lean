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

/-- A signed position belongs to the first part of the placement. -/
theorem ray_inclusion_mark (m l : Fin n → ℕ) (y : signedSlots m) :
    rayMark m l (rayInclusion m l y).1 = true := by
  rfl

end BMSZ.Counting.Continuation.AV.Packet
