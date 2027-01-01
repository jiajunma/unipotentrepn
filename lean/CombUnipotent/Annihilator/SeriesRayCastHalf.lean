import CombUnipotent.Annihilator.SeriesRayMultiplier

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- Double the cast half-height. -/
theorem ray_cast_half (a : ℕ) : 2 * Complex.ofReal ((a : ℝ) / 2) = (a : ℂ) := by push_cast; ring

end BMSZ.Counting.Continuation.AV.Packet
