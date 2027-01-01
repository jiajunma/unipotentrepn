import CombUnipotent.Annihilator.SeriesRayData

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- The maximal exponent has ratio one. -/
theorem ray_equal (a b : ι → ℝ) (t : ℝ) : axisRatio a b a t = 1 := by
  rw [axisRatio, sub_self, Real.exp_zero]

end BMSZ.Counting.Continuation.AV.Packet
