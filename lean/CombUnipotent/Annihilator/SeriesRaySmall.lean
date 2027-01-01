import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayPlacement
import CombUnipotent.Annihilator.SeriesRayMarks

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The reversed exponential is at most one. -/
theorem ray_small (u v : ℝ) (h : v ≤ u) : Real.exp (v - u) ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr h)

end BMSZ.Counting.Continuation.AV.Packet
