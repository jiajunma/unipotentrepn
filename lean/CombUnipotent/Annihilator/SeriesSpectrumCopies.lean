import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumSize
import CombUnipotent.Annihilator.SeriesSpectrumSlots

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- Count all copies of one length. -/
theorem spectrum_copies (d k r : ℕ) :
    (∑ z : Fin d × Fin (k + 1), if stringEntry k z.2.val = r then 1 else 0 : ℕ) =
      d * stringCount k r := by
  rw [Fintype.sum_prod_type]
  simp only [spectrum_size k r]
  simp

end BMSZ.Counting.Continuation.AV.Packet
