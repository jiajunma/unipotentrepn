import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumCount
import CombUnipotent.Annihilator.SeriesSpectrumFactor

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- No cancellation in a nonempty family with a common nonzero factor. -/
theorem spectrum_weight (A : Finset ι)
    (u : Finset κ)
    (F : κ → Finset ι)
    (w : κ → ℂ)
    (q : κ → ℕ)
    (c : ℂ)
    (hw : ∀ k ∈ u, w k = c * (q k : ℂ))
    (hc : c ≠ 0)
    (hp : ∃ k ∈ u, A = F k ∧ 0 < q k) :
    probeWeight A u F w ≠ 0 := by
  rw [spectrum_factor A u F w q c hw]
  apply mul_ne_zero hc
  exact_mod_cast (spectrum_count A u F q hp).ne'

end BMSZ.Counting.Continuation.AV.Packet
