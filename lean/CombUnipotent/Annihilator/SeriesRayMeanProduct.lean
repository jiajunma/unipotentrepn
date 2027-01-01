import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayAlternant

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 1600000

/-- Product of the geometric denominators. -/
theorem ray_mean_product (u : Fin n → ℝ) : (∏ p ∈ rayPairs n, Real.exp ((u p.1 + u p.2) / 2)) = Real.exp (rayMeanLog u) := by
  rw [rayMeanLog]
  exact (Real.exp_sum (rayPairs n) (fun p => (u p.1 + u p.2) / 2)).symm

end BMSZ.Counting.Continuation.AV.Packet
