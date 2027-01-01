import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayMaximal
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

/-- A canonical placement realizes the common heights and has a separated order. -/
theorem ray_order_exists
    (k : β → ℕ) (e : ι ≃ raySlots k)
    (a b : ι → ℝ)
    (ha : ∀ i, a i = (rayHeight k (e i) : ℝ)) :
    ∃ δ : ι → Bool, rayExponent k e δ = a ∧ rayOrder k e δ a b := by
  have h := ray_maximal k e a ha
  exact ⟨rayFlip k e, h, ray_order k e (rayFlip k e) a b h⟩

end BMSZ.Counting.Continuation.AV.Packet
