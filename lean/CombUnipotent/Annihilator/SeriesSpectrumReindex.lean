import CombUnipotent.Annihilator.SeriesSpectrumData
import CombUnipotent.Annihilator.SeriesSpectrumSlots

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Module
open scoped Classical
variable {n : ℕ} {ι κ Λ : Type}

/-- Transport the indicator sum by a matching of positions. -/
theorem spectrum_reindex (a : ι → ℕ) (m : Fin n → ℕ) (A : Finset ι)
    (e : ↥A ≃ signedSlots m)
    (he : ∀ x : ↥A, a x.val = signedEntry m (e x))
    (r : Fin n) :
    (∑ i : ↥A, if a i.val = r.val then 1 else 0 : ℕ) =
      (∑ z : signedSlots m, if signedEntry m z = r.val then 1 else 0 : ℕ) := by
  calc
    _ = ∑ x : ↥A, if signedEntry m (e x) = r.val then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [he x]
    _ = _ := Equiv.sum_comp e (fun z : signedSlots m =>
      if signedEntry m z = r.val then (1 : ℕ) else 0)

end BMSZ.Counting.Continuation.AV.Packet
