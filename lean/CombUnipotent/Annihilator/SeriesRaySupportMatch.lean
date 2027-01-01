import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRaySupportEquiv
import CombUnipotent.Annihilator.SeriesRaySupportRead
import CombUnipotent.Annihilator.SeriesRaySelectedHeight
import CombUnipotent.Annihilator.SeriesRayPlacement
import CombUnipotent.Annihilator.SeriesRayMarks

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000
variable {n : ℕ}

/-- The common absolute spectrum on the signed positions. -/
theorem ray_support_match
    (m l : Fin n → ℕ)
    (e : ι ≃ raySlots (raySize m l))
    (A : ι → ℕ)
    (δ : ι → Bool)
    (hx : rayExponent (raySize m l) e δ = (fun i ↦ (A i : ℝ))) :
    ∃ f : ↥(raySupport m l e) ≃ signedSlots m, ∀ i, A i.val = signedEntry m (f i) := by
  obtain ⟨f, hf⟩ := ray_support_equiv m l e
  refine ⟨f, ?_⟩
  intro i
  exact ray_support_read m l e A (ray_selected_height (raySize m l) e δ A hx) i.val (f i) (hf i)

end BMSZ.Counting.Continuation.AV.Packet
