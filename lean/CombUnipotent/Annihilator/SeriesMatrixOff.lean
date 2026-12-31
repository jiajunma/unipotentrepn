import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesSpanOccurs

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- No occurrence contributes outside the column support. -/
theorem matrix_off
    (ks : L → List Γ) (r : L → Ω → ℕ) (p : Γ → Ω → ℕ)
    (hv : ∀ i x, ((ks i).map (fun a ↦ p a x)).sum = r i x)
    (i : L) (a : Γ) (ha : a ∈ ks i) (x : Ω) (hx : r i x = 0) :
    p a x = 0 := by
  have h := span_occurs ks r p hv i a ha x
  omega

end BMSZ.Counting.Continuation.AV.Packet
