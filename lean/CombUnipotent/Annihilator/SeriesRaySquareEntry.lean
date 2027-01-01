import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayCoefficient
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The square of the exponent is independent of reciprocation. -/
theorem ray_square_entry (k : β → ℕ) (e : ι ≃ raySlots k) (δ : ι → Bool) (i : ι) :
    (rayExponent k e δ i) ^ 2 = (rayHeight k (e i) : ℝ) ^ 2 := by
  rw [← sq_abs, ray_coefficient k e δ i]

end BMSZ.Counting.Continuation.AV.Packet
