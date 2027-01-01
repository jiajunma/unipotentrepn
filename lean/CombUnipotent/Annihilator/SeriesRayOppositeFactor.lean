import CombUnipotent.Annihilator.SeriesRayMultiplier
import CombUnipotent.Annihilator.SeriesRayOppositePositive
import CombUnipotent.Annihilator.SeriesRayOppositeNegative

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- Each factor is nonzero at the chosen half-height. -/
theorem ray_opposite_factor (a : ℕ) (w : ℤ) (z : ℂ)
    (hz : 2 * z = (w : ℂ))
    (ho : Odd ((a : ℤ) - w)) :
    (((a : ℝ) / 2 : ℝ) : ℂ) ^ 2 - z ^ 2 ≠ 0 := by
  rw [sq_sub_sq]
  apply mul_ne_zero
  · intro h
    apply ray_opposite_negative a w z hz ho
    linear_combination h
  · exact sub_ne_zero.mpr (ray_opposite_positive a w z hz ho)

end BMSZ.Counting.Continuation.AV.Packet
