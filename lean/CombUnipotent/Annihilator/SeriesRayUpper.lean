import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayFollowing
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- Sum over the later positions. -/
theorem ray_upper (i : Fin n) (x : ℝ) :
    (∑ j : Fin n, if i < j then x else 0) = ((Finset.Ioi i).card : ℝ) * x := by
  rw [← Finset.sum_filter, ray_following i, Finset.sum_const, nsmul_eq_mul]

end BMSZ.Counting.Continuation.AV.Packet
