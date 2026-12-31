import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesSpanTotal

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Identical column values give equal restricted totals in all columns. -/
theorem span_match
    (ks : L → List Γ)
    (r : L → Ω → ℕ)
    (hr : ∀ i j a, a ∈ ks i → a ∈ ks j → r i = r j)
    (p : Γ → Ω → ℕ)
    (hv : ∀ i x, ((ks i).map (fun a ↦ p a x)).sum = r i x)
    (i : L)
    (x y : Ω)
    (he : r i x = r i y) :
    ∀ j, ((ks j).map (rowPart ks r i (fun a ↦ p a x))).sum =
      ((ks j).map (rowPart ks r i (fun a ↦ p a y))).sum := by
  intro j
  rw [span_total ks r hr p hv i j x, span_total ks r hr p hv i j y, he]

end BMSZ.Counting.Continuation.AV.Packet
