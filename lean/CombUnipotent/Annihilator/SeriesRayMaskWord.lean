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

/-- The inducing monomial is a masked product over the original axes. -/
theorem ray_mask_word (k : β → ℕ) (e : ι ≃ raySlots k) (σ : β → Bool)
    (s : ι → Bool) :
    cubeWord (rayMask k e σ) s =
      (∏ i : ι, if σ (e i).1 = true then cubeSign s i else 1) := by simp only [cubeWord, rayMask, Finset.prod_filter]

end BMSZ.Counting.Continuation.AV.Packet
