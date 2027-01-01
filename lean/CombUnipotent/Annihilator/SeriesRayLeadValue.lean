import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayUndo
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The signed leading height equals the original signed entry. -/
theorem ray_lead_value (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool) (a : ι → ℝ) (hx : rayExponent k e δ = a)
    (i : ι) : raySign (δ i) * a i = rayEntry k (e i) := by
  rw [← hx]
  exact ray_undo (δ i) (rayEntry k (e i))

end BMSZ.Counting.Continuation.AV.Packet
