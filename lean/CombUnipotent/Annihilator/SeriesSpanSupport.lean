import CombUnipotent.Annihilator.SeriesSpanForms

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- A rank bounded by one is determined by its positive support. -/
theorem span_support (r : L → Ω → ℕ) (hu : ∀ i x, r i x ≤ 1) (i j : L)
    (h : ∀ x, 0 < r i x ↔ 0 < r j x) : r i = r j := by
  funext x
  have hi := hu i x
  have hj := hu j x
  have hx := h x
  omega

end BMSZ.Counting.Continuation.AV.Packet
