import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayFlipValue
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The chosen exponent is attained by the canonical reciprocal choices. -/
theorem ray_maximal (k : β → ℕ) (e : ι ≃ raySlots k) (a : ι → ℝ) (ha : ∀ i, a i = (rayHeight k (e i) : ℝ)) : rayExponent k e (rayFlip k e) = a := by
  funext i
  exact (ray_flip_value k e i).trans (ha i).symm

end BMSZ.Counting.Continuation.AV.Packet
