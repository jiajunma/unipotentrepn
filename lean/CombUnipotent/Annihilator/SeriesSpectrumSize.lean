import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumSlots

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- The indicator sum on the positions of one block. -/
theorem spectrum_size (k r : ℕ) : (∑ j : Fin (k+1), if stringEntry k j.val = r then 1 else 0 : ℕ) = stringCount k r := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if stringEntry k j = r then (1 : ℕ) else 0) (k + 1), Finset.sum_boole]
  simp [stringCount]

end BMSZ.Counting.Continuation.AV.Packet
