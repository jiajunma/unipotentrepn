import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- Reading an assigned axis recovers its position. -/
theorem ray_at_index (k : β → ℕ) (e : ι ≃ raySlots k) (z : β) (j : Fin (k z + 1)) : e (rayIndex k e z j) = (⟨z, j⟩ : raySlots k) := by
  simp [rayIndex]

end BMSZ.Counting.Continuation.AV.Packet
