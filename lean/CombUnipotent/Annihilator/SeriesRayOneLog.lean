import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayGridValue
import CombUnipotent.Annihilator.SeriesRayPositionLog
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- Exact ordered logarithm of one placed block. -/
theorem ray_one_log
    (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (u : ι → ℝ)
    (z : β) :
    rayBlockLog (rayArguments k e δ u z) = ∑ j : Fin (k z + 1), rayExponent k e δ (rayIndex k e z j) * u (rayIndex k e z j) / 2 := by
  rw [ray_grid_value]
  apply Finset.sum_congr rfl
  intro j hj
  exact ray_position_log k e δ u z j

end BMSZ.Counting.Continuation.AV.Packet
