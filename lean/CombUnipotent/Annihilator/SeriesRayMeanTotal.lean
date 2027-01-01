import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayMeanPair
import CombUnipotent.Annihilator.SeriesRayFirst
import CombUnipotent.Annihilator.SeriesRaySecond
import CombUnipotent.Annihilator.SeriesRayMeanBoth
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

/-- Each logarithm contributes half the number of other positions. -/
theorem ray_mean_total (u : Fin (n + 1) → ℝ) : rayMeanLog u = ∑ i, ((n : ℝ) / 2) * u i := by
  rw [ray_mean_pair u, ray_first u, ray_second u, ← Finset.sum_add_distrib,
    div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [ray_mean_both i (u i)]
  ring

end BMSZ.Counting.Continuation.AV.Packet
