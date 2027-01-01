import CombUnipotent.Annihilator.SeriesSpectrumData

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- The first entry is the maximal one. -/
theorem spectrum_first (k : ℕ) : stringEntry k 0 = k := by simp [stringEntry]

end BMSZ.Counting.Continuation.AV.Packet
