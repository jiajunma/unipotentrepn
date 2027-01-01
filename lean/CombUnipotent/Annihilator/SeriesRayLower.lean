import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayEarlier
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- Sum over the earlier positions. -/
theorem ray_lower (i : Fin n) (x : ℝ) :
    (∑ j : Fin n, if j < i then x else 0) = ((Finset.Iio i).card : ℝ) * x := by
  rw [← Finset.sum_filter, ray_earlier i, Finset.sum_const, nsmul_eq_mul]

end BMSZ.Counting.Continuation.AV.Packet
