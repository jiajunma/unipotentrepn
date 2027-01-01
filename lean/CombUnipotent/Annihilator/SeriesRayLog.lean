import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayTerm

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- The logarithmic difference has precisely the quadratic and linear terms. -/
theorem ray_log (a b x : ι → ℝ) (t : ℝ) :
    axisLog a b x t - axisLog a b a t =
      t ^ 2 * (∑ i, (x i - a i) * a i) + t * (∑ i, (x i - a i) * b i) := by
  unfold axisLog
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => ray_term a b x i t)

end BMSZ.Counting.Continuation.AV.Packet
