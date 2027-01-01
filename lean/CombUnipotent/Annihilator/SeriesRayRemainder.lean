import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayOneRest
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The entire real block correction tends to one, including an empty family. -/
theorem ray_remainder
    (k : β → ℕ) (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (s : ι → Bool)
    (a b : ι → ℝ)
    (h : rayOrder k e δ a b) :
    Tendsto (fun t ↦ rayRemainder k e δ s (axisPath a b t)) atTop (𝓝 1) := by
  simpa [rayRemainder] using
    tendsto_finsetProd Finset.univ (fun z _ => ray_one_rest k e δ s a b h z)

end BMSZ.Counting.Continuation.AV.Packet
