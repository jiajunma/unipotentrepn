import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayShiftContinuous
import CombUnipotent.Annihilator.SeriesRayShiftZero

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- The line through the point tends to it at the origin. -/
theorem ray_shift_at (i : ι) (u : ι → ℝ) : Tendsto (rayShift i u) (𝓝 0) (𝓝 u) := by
  have h : Tendsto (rayShift i u) (𝓝 0) (𝓝 (rayShift i u 0)) :=
    (ray_shift_continuous i u).continuousAt (x := 0)
  rw [ray_shift_zero i u] at h
  exact h

end BMSZ.Counting.Continuation.AV.Packet
