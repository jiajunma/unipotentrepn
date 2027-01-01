import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- A sum of squares of heights is unchanged by placement. -/
theorem ray_permuted (k : β → ℕ) (e : ι ≃ raySlots k) :
    (∑ i, (rayHeight k (e i) : ℝ) ^ 2) = ∑ p : raySlots k, (rayHeight k p : ℝ) ^ 2 := by
  exact Equiv.sum_comp e (fun p : raySlots k ↦ (rayHeight k p : ℝ) ^ 2)

end BMSZ.Counting.Continuation.AV.Packet
