import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayBlockFactor
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The product over all the blocks has an exact scalar exponential. -/
theorem ray_block_product
    (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (s : ι → Bool)
    (u : ι → ℝ) :
    rayFactors k e δ s u = Real.exp (∑ z, rayBlockLog (rayArguments k e δ u z)) * rayRemainder k e δ s u := by
  rw [rayFactors, rayRemainder, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro z hz
  exact ray_block_factor (raySigns k e s z) (rayArguments k e δ u z)

end BMSZ.Counting.Continuation.AV.Packet
