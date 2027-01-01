import CombUnipotent.Annihilator.SeriesRayData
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

/-- The geometric denominator collects both endpoints of each pair. -/
theorem ray_mean_pair (u : Fin n → ℝ) : rayMeanLog u = ((∑ p ∈ rayPairs n, u p.1) + (∑ p ∈ rayPairs n, u p.2)) / 2 := by
  unfold rayMeanLog
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib]

end BMSZ.Counting.Continuation.AV.Packet
