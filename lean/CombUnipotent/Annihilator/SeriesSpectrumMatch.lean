import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumAxes
import CombUnipotent.Annihilator.SeriesSpectrumReindex
import CombUnipotent.Annihilator.SeriesSpectrumPositions
import CombUnipotent.Annihilator.SeriesSpectrumSlots

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- A matching of positions determines all spectral multiplicities. -/
theorem spectrum_match (a : ι → ℕ)
    (m : Fin n → ℕ)
    (A : Finset ι)
    (e : ↥A ≃ signedSlots m)
    (he : ∀ x : ↥A, a x.val = signedEntry m (e x)) :
    axisSpectrum (n := n) a A = signedSpectrum m := by
  funext r
  exact (spectrum_axes a A r).trans ((spectrum_reindex a m A e he r).trans (spectrum_positions m r))

end BMSZ.Counting.Continuation.AV.Packet
