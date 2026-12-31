import CombUnipotent.Annihilator.SeriesSpanForms
import CombUnipotent.Annihilator.SeriesSpanSupport

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Shared occurrences identify the full column rank functions. -/
theorem span_group
    (ks : L → List Γ)
    (r : L → Ω → ℕ)
    (hu : ∀ i x, r i x ≤ 1)
    (hs : ∀ i j a, a ∈ ks i → a ∈ ks j → ∀ x, 0 < r i x ↔ 0 < r j x) :
    ∀ i j a, a ∈ ks i → a ∈ ks j → r i = r j := by
  intro i j a ha hb
  exact span_support r hu i j (hs i j a ha hb)

end BMSZ.Counting.Continuation.AV.Packet
