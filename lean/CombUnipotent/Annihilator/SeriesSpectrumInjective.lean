import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumRecover
import CombUnipotent.Annihilator.SeriesSpectrumLast

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- The absolute string multiplicities determine the signed allocation. -/
theorem spectrum_injective (n : ℕ) :
    Function.Injective (signedSpectrum (n := n)) := by
  intro m l h
  by_contra hne
  obtain ⟨r, hmr, hgt⟩ := spectrum_last m l hne
  exact hmr (spectrum_recover m l r hgt (congrFun h r))

end BMSZ.Counting.Continuation.AV.Packet
