import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumScalar

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- The projected weight is the common factor times an integer. -/
theorem spectrum_factor (A : Finset ι) (u : Finset κ) (F : κ → Finset ι) (w : κ → ℂ) (q : κ → ℕ) (c : ℂ) (hw : ∀ k ∈ u, w k = c * (q k : ℂ)) : probeWeight A u F w = c * ((∑ k ∈ u, if A = F k then q k else 0) : ℂ) := by
  classical
  unfold probeWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases h : A = F k
  · simp [h, hw k hk]
  · simp [h]

end BMSZ.Counting.Continuation.AV.Packet
