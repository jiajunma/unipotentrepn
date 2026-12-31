import CombUnipotent.Annihilator.SeriesSpanForms

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {Γ L Ω : Type}

/-- Every supported point has coefficient one. -/
theorem matrix_unit (r : L → Ω → ℕ) (hu : ∀ i x, r i x ≤ 1) (i : L) (x : Ω) (hx : 0 < r i x) : r i x = 1 := by
  have h := hu i x
  omega

end BMSZ.Counting.Continuation.AV.Packet
