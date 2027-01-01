import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumCopies
import CombUnipotent.Annihilator.SeriesSpectrumSlots

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- The slot calculation reproduces the spectrum. -/
theorem spectrum_positions (m : Fin n → ℕ) (r : Fin n) :
    (∑ z : signedSlots m, if signedEntry m z = r.val then 1 else 0 : ℕ) = signedSpectrum m r := by
  classical
  simp only [signedSpectrum, signedSlots, signedEntry]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact spectrum_copies (m k) k.val r.val

end BMSZ.Counting.Continuation.AV.Packet
