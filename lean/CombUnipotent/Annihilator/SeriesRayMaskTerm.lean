import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayMaskEntry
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

/-- Reading a masked product term in one block. -/
theorem ray_mask_term (k : β → ℕ) (e : ι ≃ raySlots k) (σ : β → Bool) (s : ι → Bool) (z : β) (j : Fin (k z + 1)) :
    (fun i : ι ↦ if σ (e i).1 = true then cubeSign s i else 1) (rayIndex k e z j) =
      (if σ z = true then cubeSign s (rayIndex k e z j) else 1) := by
  dsimp only
  rw [ray_mask_entry k e σ z j]

end BMSZ.Counting.Continuation.AV.Packet
