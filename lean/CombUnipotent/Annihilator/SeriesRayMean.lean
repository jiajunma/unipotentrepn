import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

/-- The ratio of the first exponential to the geometric mean. -/
theorem ray_mean (u v : ℝ) : Real.exp u / Real.exp ((u + v) / 2) = Real.exp ((u - v) / 2) := by
  rw [← Real.exp_sub]
  congr 1
  ring

end BMSZ.Counting.Continuation.AV.Packet
