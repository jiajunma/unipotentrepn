import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumMatch
import CombUnipotent.Annihilator.SeriesSpectrumSlots

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- All leading assignments read the same spectrum. -/
theorem spectrum_tally (a : ι → ℕ) (m : Λ → Fin n → ℕ) (u : Λ → Finset κ)
    (F : Λ → κ → Finset ι)
    (ha : ∀ i k, k ∈ u i → ∃ e : ↥(F i k) ≃ signedSlots (m i),
      ∀ x : ↥(F i k), a x.val = signedEntry (m i) (e x)) :
    ∀ i k, k ∈ u i → axisSpectrum (n := n) a (F i k) = signedSpectrum (m i) := by
  intro i k hk
  obtain ⟨e, he⟩ := ha i k hk
  exact spectrum_match a (m i) (F i k) e he

end BMSZ.Counting.Continuation.AV.Packet
