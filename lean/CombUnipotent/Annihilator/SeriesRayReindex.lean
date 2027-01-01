import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRaySlotSum
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- Sum a function on the axes in the order of the placement. -/
theorem ray_reindex (k : β → ℕ) (e : ι ≃ raySlots k)
    (f : ι → ℝ) :
    (∑ z, ∑ j : Fin (k z + 1), f (rayIndex k e z j)) = ∑ i, f i := by
  calc
    (∑ z, ∑ j : Fin (k z + 1), f (rayIndex k e z j)) =
        ∑ p : raySlots k, f (e.symm p) :=
      (ray_slot_sum k (fun p ↦ f (e.symm p))).symm
    _ = ∑ i, f i := Equiv.sum_comp e.symm f

end BMSZ.Counting.Continuation.AV.Packet
