import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayHeight
import CombUnipotent.Annihilator.SeriesRayFlipNegative
import CombUnipotent.Annihilator.SeriesRayFlipPositive
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The canonical choice realizes the absolute string. -/
theorem ray_flip_value
    (k : β → ℕ) (e : ι ≃ raySlots k)
    (i : ι) :
    rayExponent k e (rayFlip k e) i = (rayHeight k (e i) : ℝ) := by
  unfold rayExponent
  rw [ray_height]
  by_cases h : rayEntry k (e i) < 0
  · rw [ray_flip_negative k e i h, neg_one_mul, abs_of_neg h]
  · rw [ray_flip_positive k e i (le_of_not_gt h), one_mul,
      abs_of_nonneg (le_of_not_gt h)]

end BMSZ.Counting.Continuation.AV.Packet
