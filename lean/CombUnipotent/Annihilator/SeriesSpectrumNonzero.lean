import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumWeight
import CombUnipotent.Annihilator.SeriesSpectrumSlots

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- Every chosen monomial has a nonzero total weight. -/
theorem spectrum_nonzero
    (u : Λ → Finset κ)
    (F : Λ → κ → Finset ι)
    (w : Λ → κ → ℂ)
    (q : Λ → κ → ℕ)
    (c : Λ → ℂ)
    (hc : ∀ i, c i ≠ 0)
    (hq : ∀ i k, k ∈ u i → 0 < q i k)
    (hw : ∀ i k, k ∈ u i → w i k = c i * (q i k : ℂ))
    (B : Λ → Finset ι)
    (hB : ∀ i, ∃ k ∈ u i, B i = F i k) :
    ∀ i, probeWeight (B i) (u i) (F i) (w i) ≠ 0 := by
  intro i
  refine spectrum_weight (B i) (u i) (F i) (w i) (q i) (c i) (hw i) (hc i) ?_
  obtain ⟨k, hk, hBk⟩ := hB i
  exact ⟨k, hk, hBk, hq i k hk⟩

end BMSZ.Counting.Continuation.AV.Packet
