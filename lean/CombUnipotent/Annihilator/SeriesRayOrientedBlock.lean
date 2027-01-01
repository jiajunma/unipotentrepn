import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayVandermonde
import CombUnipotent.Annihilator.SeriesRayMeanProduct
import CombUnipotent.Annihilator.SeriesRayOrderedFactor
import CombUnipotent.Annihilator.SeriesRayPairIndex
import CombUnipotent.Annihilator.SeriesRayAlternant

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 1600000

/-- The ordered block is a signed Vandermonde determinant over a common denominator. -/
theorem ray_oriented_block
    (s : Fin n → Bool) (u : Fin n → ℝ)
    (h : Antitone u) :
    rayBlock s u = (rayOrientation s * (Matrix.vandermonde (rayEigen s u)).det) / Real.exp (rayMeanLog u) := by
  rw [ray_vandermonde, ← ray_mean_product]
  unfold rayBlock rayOrientation
  rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  simpa only [rayEigen] using
    ray_ordered_factor (s p.1) (s p.2) (u p.1) (u p.2)
      (h ((ray_pair_index p).mp hp).le)

end BMSZ.Counting.Continuation.AV.Packet
