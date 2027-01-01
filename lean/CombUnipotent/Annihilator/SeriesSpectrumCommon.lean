import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumInjective
import CombUnipotent.Annihilator.SeriesSpectrumSlots

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- A subset shared by two assignments identifies the allocation. -/
theorem spectrum_common
    (a : ι → ℕ)
    (m : Λ → Fin n → ℕ)
    (u : Λ → Finset κ)
    (F : Λ → κ → Finset ι)
    (ht : ∀ i k, k ∈ u i → axisSpectrum (n := n) a (F i k) = signedSpectrum (m i))
    (i j : Λ) (k l : κ)
    (hk : k ∈ u i) (hl : l ∈ u j)
    (he : F i k = F j l) :
    m i = m j := by
  apply spectrum_injective n
  rw [← ht i k hk, ← ht j l hl, he]

end BMSZ.Counting.Continuation.AV.Packet
