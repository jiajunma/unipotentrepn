import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayGridDifference
import CombUnipotent.Annihilator.SeriesRayFirst
import CombUnipotent.Annihilator.SeriesRaySecond
import CombUnipotent.Annihilator.SeriesRayBalance
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The exact doubled string in the chosen order. -/
theorem ray_grid_log
    (u : Fin n → ℝ) :
    rayBlockLog u = (∑ i : Fin n, ((n : ℝ) - 1 - 2 * (i.val : ℝ)) * u i / 2) := by
  rw [ray_grid_difference u, ray_first u, ray_second u]
  rw [← Finset.sum_sub_distrib]
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← sub_mul, ray_balance i]

end BMSZ.Counting.Continuation.AV.Packet
