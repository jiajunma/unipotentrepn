import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumFirst

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- The largest absolute entry occurs even in a block of size one. -/
theorem spectrum_positive (k : ℕ) : 0 < stringCount k k := by
  apply Finset.card_pos.mpr
  refine ⟨0, Finset.mem_filter.mpr ⟨?_, spectrum_first k⟩⟩
  exact Finset.mem_range.mpr (Nat.succ_pos k)

end BMSZ.Counting.Continuation.AV.Packet
