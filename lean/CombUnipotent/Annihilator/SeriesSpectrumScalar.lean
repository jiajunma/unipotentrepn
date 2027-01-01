import CombUnipotent.Annihilator.SeriesSpectrumData

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- The common scalar factors out of a selected assignment. -/
theorem spectrum_scalar (A : Finset ι) (B : Finset ι) (c : ℂ) (x : ℕ) (y : ℂ) (hy : y = c * (x : ℂ)) : (if A = B then y else 0) = c * ((if A = B then x else 0 : ℕ) : ℂ) := by
  by_cases h : A = B <;> simp [h, hy]

end BMSZ.Counting.Continuation.AV.Packet
