import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayCastAbsolute
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The absolute string entry is the real absolute value. -/
theorem ray_height (k : β → ℕ) (p : raySlots k) : (rayHeight k p : ℝ) = |rayEntry k p| := by
  unfold rayHeight stringEntry
  rw [ray_cast_absolute]
  simp [rayEntry]

end BMSZ.Counting.Continuation.AV.Packet
