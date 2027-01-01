import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumCommon
import CombUnipotent.Annihilator.SeriesSpectrumTally
import CombUnipotent.Annihilator.SeriesSpectrumSlots

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- A selected subset excludes every different signed list. -/
theorem spectrum_separate (a : ι → ℕ)
    (m : Λ → Fin n → ℕ)
    (u : Λ → Finset κ)
    (F : Λ → κ → Finset ι)
    (ha : ∀ i k, k ∈ u i → ∃ e : ↥(F i k) ≃ signedSlots (m i), ∀ x : ↥(F i k), a x.val = signedEntry (m i) (e x))
    (B : Λ → Finset ι)
    (hB : ∀ i, ∃ k ∈ u i, B i = F i k) :
    ∀ i j k, k ∈ u j → B i = F j k → m i = m j := by
  intro i j k hk he
  obtain ⟨l, hl, hBl⟩ := hB i
  exact spectrum_common a m u F (spectrum_tally a m u F ha) i j l k hl hk (hBl.symm.trans he)

end BMSZ.Counting.Continuation.AV.Packet
