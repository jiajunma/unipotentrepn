import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayRemainder
import CombUnipotent.Annihilator.SeriesRayOrder
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- An assignment at the maximal exponent always has unit limiting correction. -/
theorem ray_leading_rest (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool) (s : ι → Bool) (a b : ι → ℝ)
    (hx : rayExponent k e δ = a) :
    Tendsto (fun t ↦ rayRemainder k e δ s (axisPath a b t)) atTop (𝓝 1) := by
  exact ray_remainder k e δ s a b (ray_order k e δ a b hx)

end BMSZ.Counting.Continuation.AV.Packet
