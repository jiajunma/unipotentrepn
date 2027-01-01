import CombUnipotent.Annihilator.SeriesRayData

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- The negative quadratic coefficient eventually dominates the linear term. -/
theorem ray_slope (c d t : ℝ) (hc : c < 0) (ht : (d + 1) / (-c) ≤ t) : t * c + d ≤ -1 := by
  have h := (div_le_iff₀ (neg_pos.mpr hc)).mp ht
  linarith

end BMSZ.Counting.Continuation.AV.Packet
