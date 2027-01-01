import CombUnipotent.Annihilator.SeriesRayData

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- A scalar path goes to positive infinity. -/
theorem ray_positive (c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) : Tendsto (fun t : ℝ ↦ 2 * (t ^ 2 * c + t * d)) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro r
  have hd' : 0 < 2 * d := mul_pos (by norm_num) hd
  filter_upwards [eventually_ge_atTop (r / (2 * d))] with t ht
  have hmul : r ≤ t * (2 * d) := (div_le_iff₀ hd').mp ht
  have hsq : 0 ≤ t ^ 2 * c := mul_nonneg (sq_nonneg t) hc
  nlinarith

end BMSZ.Counting.Continuation.AV.Packet
