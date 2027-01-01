import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRaySupportMatch
import CombUnipotent.Annihilator.SeriesRayChoices

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {n : ℕ}
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000

/-- Top assignments retain the multiset of all signed strings. -/
theorem ray_choice_slots
    (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l))
    (A : ι → ℕ)
    (b : ι → ℝ)
    (p : rayChoice ι)
    (hx : rayVector m l e p = rayAxis A) :
    ∃ f : ↥(rayAxes m l e p) ≃ signedSlots m, ∀ i, A i.val = signedEntry m (f i) := by
  exact ray_support_match m l (rayPlace m l e p) A p.2 hx

end BMSZ.Counting.Continuation.AV.Packet
