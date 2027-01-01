import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayMaskMem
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

/-- Taking the inverse placement preserves the selection condition. -/
theorem ray_mark_inverse (k : β → ℕ) (e : ι ≃ raySlots k)
    (σ : β → Bool) (p : rayMarked k σ) :
    e.symm p.val ∈ rayMask k e σ := by
  apply (ray_mask_mem k e σ _).mpr
  rw [e.apply_symm_apply]
  exact p.property

end BMSZ.Counting.Continuation.AV.Packet
