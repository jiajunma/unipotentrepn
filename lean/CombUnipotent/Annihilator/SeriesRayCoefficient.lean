import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayBit
import CombUnipotent.Annihilator.SeriesRayHeight
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- A reciprocal changes the sign of the string entry without changing its magnitude. -/
theorem ray_coefficient (k : β → ℕ) (e : ι ≃ raySlots k) (δ : ι → Bool) (i : ι) : abs (rayExponent k e δ i) = (rayHeight k (e i) : ℝ) := by
  unfold rayExponent
  rw [abs_mul, ray_bit, one_mul]
  exact (ray_height k (e i)).symm

end BMSZ.Counting.Continuation.AV.Packet
