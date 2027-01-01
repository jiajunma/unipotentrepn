import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayBlockProduct
import CombUnipotent.Annihilator.SeriesRayPathLog
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The full absolute determinant product on an arbitrary path. -/
theorem ray_path_product
    (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (s : ι → Bool)
    (a b : ι → ℝ)
    (t : ℝ) :
    rayFactors k e δ s (axisPath a b t) = rayRemainder k e δ s (axisPath a b t) * Real.exp (axisLog a b (rayExponent k e δ) t) := by
  rw [ray_block_product k e δ s (axisPath a b t),
    ray_path_log k e δ a b t]
  exact mul_comm _ _

end BMSZ.Counting.Continuation.AV.Packet
