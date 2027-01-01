import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRaySquared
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

/-- The unordered sign difference has a normalized factor. -/
theorem ray_reduced (s r : Bool) (u v : ℝ) : raySign s * (raySign s - raySign r * Real.exp (v - u)) = 1 - raySign s * raySign r * Real.exp (v - u) := by
  rw [mul_sub, ← pow_two, ray_squared, ← mul_assoc]

end BMSZ.Counting.Continuation.AV.Packet
