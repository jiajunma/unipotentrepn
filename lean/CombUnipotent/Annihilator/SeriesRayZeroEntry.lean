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

/-- Either reciprocal choice has zero exponent at a middle entry. -/
theorem ray_zero_entry (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool) (i : ι)
    (h : rayHeight k (e i) = 0) :
    rayExponent k e δ i = 0 := by
  apply abs_eq_zero.mp
  rw [ray_coefficient, h, Nat.cast_zero]

end BMSZ.Counting.Continuation.AV.Packet
