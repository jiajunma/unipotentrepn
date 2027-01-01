import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumSlots

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- The selected axes count as an indicator sum. -/
theorem spectrum_axes (a : ι → ℕ) (A : Finset ι) (r : Fin n) :
    axisSpectrum a A r = (∑ i : ↥A, if a i.val = r.val then 1 else 0 : ℕ) := by
  rw [axisSpectrum, Finset.sum_coe_sort A (fun x ↦ if a x = r.val then (1 : ℕ) else 0),
    Finset.sum_boole, Nat.cast_id]

end BMSZ.Counting.Continuation.AV.Packet
