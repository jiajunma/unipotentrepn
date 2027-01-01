import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumSlots

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- Choose one monomial from every nonempty list. -/
theorem spectrum_choose (u : Λ → Finset κ) (F : Λ → κ → Finset ι)
    (hu : ∀ i, (u i).Nonempty) :
    ∃ B : Λ → Finset ι, ∀ i, ∃ k ∈ u i, B i = F i k := by
  classical
  refine ⟨fun i ↦ F i (Classical.choose (hu i)), fun i ↦ ?_⟩
  exact ⟨Classical.choose (hu i), Classical.choose_spec (hu i), rfl⟩

end BMSZ.Counting.Continuation.AV.Packet
