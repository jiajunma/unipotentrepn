import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRaySlope

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- A quadratic with negative leading coefficient tends to negative infinity. -/
theorem ray_quadratic (c d : ℝ) (hc : c < 0) :
    Tendsto (fun t : ℝ ↦ t ^ 2 * c + t * d) atTop atBot := by
  refine tendsto_atBot.2 ?_
  intro r
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (-r), eventually_ge_atTop ((d + 1) / (-c))] with t ht0 htr ht
  have hs := ray_slope c d t hc ht
  have hm := mul_le_mul_of_nonneg_left hs ht0
  calc
    t ^ 2 * c + t * d = t * (t * c + d) := by ring
    _ ≤ t * (-1) := hm
    _ ≤ r := by linarith

end BMSZ.Counting.Continuation.AV.Packet
