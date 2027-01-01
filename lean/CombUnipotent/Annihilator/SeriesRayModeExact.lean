import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayModeExpand
import CombUnipotent.Annihilator.SeriesRayModeProduct
import CombUnipotent.Annihilator.SeriesRayModes

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000
variable {n : ℕ}
set_option synthInstance.maxHeartbeats 220000

/-- On the chamber the product equals its full exponential polynomial. -/
theorem ray_mode_exact
    (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (s : ι → Bool)
    (u : ι → ℝ)
    (h : ∀ z, Antitone (rayArguments k e δ u z)) :
    rayFactors k e δ s u = rayModeSum k e δ s u := by
  rw [ray_mode_expand k e δ s u h]
  apply Finset.sum_congr rfl
  intro π hπ
  exact ray_mode_product k e δ s π u

end BMSZ.Counting.Continuation.AV.Packet
