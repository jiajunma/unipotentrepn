import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayAlternant

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 1600000

/-- A sign times a positive exponential is bounded by it. -/
theorem ray_sign_positive (s : Bool) (u : ℝ) : raySign s * Real.exp u ≤ Real.exp u := by
  cases s <;> simp [raySign] <;> linarith [Real.exp_pos u]

end BMSZ.Counting.Continuation.AV.Packet
