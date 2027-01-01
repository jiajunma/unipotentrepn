import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayReverse
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The smaller exponential is negligible in a separated pair. -/
theorem ray_ratio (u v : ℝ → ℝ) (h : Tendsto (fun t ↦ u t - v t) atTop atTop) :
    Tendsto (fun t ↦ Real.exp (v t - u t)) atTop (𝓝 0) := by
  exact Real.tendsto_exp_atBot.comp (ray_reverse u v h)

end BMSZ.Counting.Continuation.AV.Packet
