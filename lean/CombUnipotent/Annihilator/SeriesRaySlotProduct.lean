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

/-- A product over all axes can be taken block by block. -/
theorem ray_slot_product (k : β → ℕ) (e : ι ≃ raySlots k)
    (f : ι → ℂ) :
    (∏ z : β, ∏ j : Fin (k z + 1), f (rayIndex k e z j)) = ∏ i, f i := by
  have h := Equiv.prod_comp e.symm f
  rw [Fintype.prod_sigma] at h
  simp only [rayIndex]
  exact h

end BMSZ.Counting.Continuation.AV.Packet
