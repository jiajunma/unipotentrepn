import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayLeadValue
import CombUnipotent.Annihilator.SeriesRayAtIndex
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- Leading heights in the order of a block. -/
theorem ray_lead_position
    (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool) (a : ι → ℝ)
    (hx : rayExponent k e δ = a)
    (z : β) (j : Fin (k z + 1)) :
    raySign (δ (rayIndex k e z j)) * a (rayIndex k e z j) =
      rayEntry k ⟨z, j⟩ := by
  rw [ray_lead_value k e δ a hx, ray_at_index k e z j]

end BMSZ.Counting.Continuation.AV.Packet
