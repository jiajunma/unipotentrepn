import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayRest
import CombUnipotent.Annihilator.SeriesRayPlacement

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000

/-- The correction of one ordered block tends to one. -/
theorem ray_one_rest (k : β → ℕ) (e : ι ≃ raySlots k) (δ : ι → Bool)
    (s : ι → Bool) (a b : ι → ℝ) (h : rayOrder k e δ a b) (z : β) :
    Tendsto (fun t ↦ rayRest (raySigns k e s z)
      (rayArguments k e δ (axisPath a b t) z)) atTop (𝓝 1) := by
  exact ray_rest (raySigns k e s z)
    (fun t ↦ rayArguments k e δ (axisPath a b t) z) (h z)

end BMSZ.Counting.Continuation.AV.Packet
