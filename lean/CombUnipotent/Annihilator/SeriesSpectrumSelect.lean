import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumChoose
import CombUnipotent.Annihilator.SeriesSpectrumSeparate
import CombUnipotent.Annihilator.SeriesSpectrumNonzero
import CombUnipotent.Annihilator.SeriesSpectrumSlots

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- A simultaneous separating family of surviving monomials. -/
theorem spectrum_select (a : ι → ℕ)
    (m : Λ → Fin n → ℕ)
    (u : Λ → Finset κ)
    (F : Λ → κ → Finset ι)
    (w : Λ → κ → ℂ)
    (q : Λ → κ → ℕ)
    (c : Λ → ℂ)
    (hu : ∀ i, (u i).Nonempty)
    (hc : ∀ i, c i ≠ 0)
    (hq : ∀ i k, k ∈ u i → 0 < q i k)
    (hw : ∀ i k, k ∈ u i → w i k = c i * (q i k : ℂ))
    (ha : ∀ i k, k ∈ u i → ∃ e : ↥(F i k) ≃ signedSlots (m i), ∀ x : ↥(F i k), a x.val = signedEntry (m i) (e x)) :
    ∃ B : Λ → Finset ι, (∀ i j k, k ∈ u j → B i = F j k → m i = m j) ∧ (∀ i, probeWeight (B i) (u i) (F i) (w i) ≠ 0) := by
  obtain ⟨B, hB⟩ := spectrum_choose u F hu
  exact ⟨B, spectrum_separate a m u F ha B hB,
    spectrum_nonzero u F w q c hc hq hw B hB⟩

end BMSZ.Counting.Continuation.AV.Packet
