import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayMonomial
import CombUnipotent.Annihilator.SeriesRayAlternant

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 1600000

/-- The exact exponential and signs of one permutation. -/
theorem ray_permutation_product (s : Fin n → Bool) (u : Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign π : ℤ) : ℝ) * (∏ i, (rayEigen s u (π i)) ^ i.val) =
      rayWeight s π * Real.exp (rayPowerLog u π) := by
  simp only [ray_monomial]
  rw [Finset.prod_mul_distrib]
  unfold rayWeight rayPowerLog
  rw [Real.exp_sum]
  ring

end BMSZ.Counting.Continuation.AV.Packet
