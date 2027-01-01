import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumEntry

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- Larger numbers cannot occur in this block. -/
theorem spectrum_vanish (k r : ℕ) (h : k < r) : stringCount k r = 0 := by
  have h_empty : (Finset.range (k + 1)).filter (fun j ↦ stringEntry k j = r) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hj' := Finset.mem_filter.mp hj
    have hjk : j ≤ k := by
      have hj'' := Finset.mem_range.mp hj'.1
      omega
    have hs := spectrum_entry k j hjk
    omega
  simp only [stringCount, h_empty, Finset.card_empty]

end BMSZ.Counting.Continuation.AV.Packet
