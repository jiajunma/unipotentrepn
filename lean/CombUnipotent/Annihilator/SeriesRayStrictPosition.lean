import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayLeadPosition
import CombUnipotent.Annihilator.SeriesRayEntryOrder
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The first coefficients in each block strictly decrease. -/
theorem ray_strict_position (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool) (a : ι → ℝ) (hx : rayExponent k e δ = a)
    (z : β) (i j : Fin (k z + 1)) (h : i < j) :
    raySign (δ (rayIndex k e z j)) * a (rayIndex k e z j) <
      raySign (δ (rayIndex k e z i)) * a (rayIndex k e z i) := by
  rw [ray_lead_position k e δ a hx z j, ray_lead_position k e δ a hx z i]
  exact ray_entry_order k z i j h

end BMSZ.Counting.Continuation.AV.Packet
