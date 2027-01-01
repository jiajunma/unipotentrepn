import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The block logarithm is half the difference of the endpoint sums. -/
theorem ray_grid_difference (u : Fin n → ℝ) : rayBlockLog u = ((∑ p ∈ rayPairs n, u p.1) - (∑ p ∈ rayPairs n, u p.2)) / 2 := by
  unfold rayBlockLog
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib]

end BMSZ.Counting.Continuation.AV.Packet
