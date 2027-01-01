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

/-- Split a sum into the positions of its blocks. -/
theorem ray_slot_sum (k : β → ℕ) (F : raySlots k → ℝ) :
    (∑ p : raySlots k, F p) = ∑ z, ∑ j : Fin (k z + 1), F ⟨z, j⟩ := by
  exact Fintype.sum_sigma F

end BMSZ.Counting.Continuation.AV.Packet
