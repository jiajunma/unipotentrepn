import CombUnipotent.Annihilator.SeriesSpectrumData

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- A doubled absolute entry is bounded by the first. -/
theorem spectrum_entry (k j : ℕ) (h : j ≤ k) : stringEntry k j ≤ k := by
  unfold stringEntry
  omega

end BMSZ.Counting.Continuation.AV.Packet
