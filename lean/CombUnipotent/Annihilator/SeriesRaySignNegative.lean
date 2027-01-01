import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayAlternant

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 1600000

/-- A signed exponential is bounded below by the negative exponential. -/
theorem ray_sign_negative (s : Bool) (u : ℝ) : -Real.exp u ≤ raySign s * Real.exp u := by
  cases s <;> simp [raySign]
  linarith [Real.exp_pos u]

end BMSZ.Counting.Continuation.AV.Packet
