import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumOutside

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- Agreement of larger lengths gives agreement off the selected diagonal. -/
theorem spectrum_erase (m l : Fin n → ℕ) (r : Fin n)
    (h : ∀ k : Fin n, r < k → m k = l k) :
    (∑ k ∈ (Finset.univ : Finset (Fin n)).erase r, m k * stringCount k.val r.val) =
      ∑ k ∈ (Finset.univ : Finset (Fin n)).erase r, l k * stringCount k.val r.val := by
  apply Finset.sum_congr rfl
  intro k hk
  exact spectrum_outside m l r h k (Finset.mem_erase.mp hk).1

end BMSZ.Counting.Continuation.AV.Packet
