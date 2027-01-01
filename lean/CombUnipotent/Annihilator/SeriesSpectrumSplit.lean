import CombUnipotent.Annihilator.SeriesSpectrumData

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- Separate a row length from all the other lengths. -/
theorem spectrum_split (m : Fin n → ℕ) (r : Fin n) :
    signedSpectrum m r =
      m r * stringCount r.val r.val +
        ∑ k ∈ (Finset.univ : Finset (Fin n)).erase r, m k * stringCount k.val r.val := by
  unfold signedSpectrum
  exact (Finset.add_sum_erase Finset.univ (fun k : Fin n ↦ m k * stringCount k.val r.val) (Finset.mem_univ r)).symm

end BMSZ.Counting.Continuation.AV.Packet
