import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayReindex
import CombUnipotent.Annihilator.SeriesRayOneLog
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The sum of all block logarithms is the axis pairing. -/
theorem ray_all_logs
    (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (u : ι → ℝ) :
    (∑ z, rayBlockLog (rayArguments k e δ u z)) = (∑ i, rayExponent k e δ i * u i / 2) := by
  rw [← ray_reindex k e (fun i ↦ rayExponent k e δ i * u i / 2)]
  exact Finset.sum_congr rfl (fun z _ ↦ ray_one_log k e δ u z)

end BMSZ.Counting.Continuation.AV.Packet
