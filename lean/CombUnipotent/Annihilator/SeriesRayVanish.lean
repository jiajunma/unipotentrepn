import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayEscape

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]

/-- The exponential ratio tends to zero off the maximal vector. -/
theorem ray_vanish (a b x : ι → ℝ)
    (he : (∑ i, (x i) ^ 2) = (∑ i, (a i) ^ 2))
    (hne : x ≠ a) :
    Tendsto (axisRatio a b x) atTop (𝓝 0) := by
  unfold axisRatio
  exact Real.tendsto_exp_atBot.comp (ray_escape a b x he hne)

end BMSZ.Counting.Continuation.AV.Packet
