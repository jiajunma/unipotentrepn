import CombUnipotent.Annihilator.SeriesRayOperators
import CombUnipotent.Annihilator.SeriesRayEventualBlock

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {κ : Type}
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 250000
variable {β : Type} [Fintype β]

/-- The quadratic path lies in the strict chamber eventually. -/
theorem ray_eventual_chamber
    (k : β → ℕ)
    (e : ι ≃ raySlots k)
    (δ : ι → Bool)
    (a b : ι → ℝ)
    (h : rayOrder k e δ a b) :
    ∀ᶠ t in atTop, ∀ z, StrictAnti (rayArguments k e δ (axisPath a b t) z) := by
  exact Filter.eventually_all.mpr (fun z => ray_eventual_block k e δ a b h z)

end BMSZ.Counting.Continuation.AV.Packet
