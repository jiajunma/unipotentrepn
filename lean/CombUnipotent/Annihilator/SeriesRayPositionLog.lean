import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayEntryAt
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The reciprocal choice moves from the logarithm to the exponent. -/
theorem ray_position_log (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool) (u : ι → ℝ) (z : β) (j : Fin (k z + 1)) :
    ((k z : ℝ) - 2 * (j.val : ℝ)) * rayArguments k e δ u z j / 2 =
      rayExponent k e δ (rayIndex k e z j) * u (rayIndex k e z j) / 2 := by
  unfold rayArguments rayExponent
  rw [ray_entry_at k e z j]
  ring

end BMSZ.Counting.Continuation.AV.Packet
