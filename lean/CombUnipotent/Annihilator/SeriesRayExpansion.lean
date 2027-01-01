import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayOrientedBlock
import CombUnipotent.Annihilator.SeriesRayDeterminant
import CombUnipotent.Annihilator.SeriesRayAlternant

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 1600000

/-- The normalized determinant is an exact finite exponential sum on the ordered chamber. -/
theorem ray_expansion
    (s : Fin n → Bool) (u : Fin n → ℝ)
    (h : Antitone u) :
    rayBlock s u = ∑ π : Equiv.Perm (Fin n), (rayOrientation s * rayWeight s π) * Real.exp (rayPowerLog u π - rayMeanLog u) := by
  rw [ray_oriented_block s u h, ray_determinant s u]
  rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro π hπ
  rw [Real.exp_sub]
  ring

end BMSZ.Counting.Continuation.AV.Packet
