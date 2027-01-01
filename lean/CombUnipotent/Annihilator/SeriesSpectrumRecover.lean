import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumPositive
import CombUnipotent.Annihilator.SeriesSpectrumErase
import CombUnipotent.Annihilator.SeriesSpectrumSplit

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- Recover the number of copies at a selected length. -/
theorem spectrum_recover (m l : Fin n → ℕ)
    (r : Fin n)
    (h : ∀ k : Fin n, r < k → m k = l k)
    (he : signedSpectrum m r = signedSpectrum l r) :
    m r = l r := by
  rw [spectrum_split m r, spectrum_split l r, spectrum_erase m l r h] at he
  exact Nat.eq_of_mul_eq_mul_right (spectrum_positive r.val) (Nat.add_right_cancel he)

end BMSZ.Counting.Continuation.AV.Packet
