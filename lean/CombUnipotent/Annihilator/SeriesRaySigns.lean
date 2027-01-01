import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayMaskWord
import CombUnipotent.Annihilator.SeriesRaySlotProduct
import CombUnipotent.Annihilator.SeriesRayMaskTerm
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

/-- The blockwise inducing signs give the full sign word. -/
theorem ray_signs
    (k : β → ℕ) (e : ι ≃ raySlots k)
    (σ : β → Bool)
    (s : ι → Bool) :
    cubeWord (rayMask k e σ) s = (∏ z : β, ∏ j : Fin (k z + 1), if σ z = true then cubeSign s (rayIndex k e z j) else 1) := by
  rw [ray_mask_word]
  rw [← ray_slot_product k e (fun i : ι ↦ if σ (e i).1 = true then cubeSign s i else 1)]
  apply Finset.prod_congr rfl
  intro z _
  apply Finset.prod_congr rfl
  intro j _
  exact ray_mask_term k e σ s z j

end BMSZ.Counting.Continuation.AV.Packet
