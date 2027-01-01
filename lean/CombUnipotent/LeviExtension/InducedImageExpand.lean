import CombUnipotent.LeviExtension.InducedGradeTruncate
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The form product has exactly two nonconstant grades. -/
theorem radical_upper_product (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hs : s 1 = 1) (hgs : ∀ d x, radicalGrade l d x → radicalGrade l d (s x)) (x h : Matrix κ κ ℂ) (hx : radicalGrade l 1 x) (hh : radicalGrade l 2 h) : s (1 + (x + h)) * (1 + (x + h)) = 1 + ((s x + x) + (s h + h + s x * x)) := by
  have hp := radical_grade_truncate l hl (s x) (s h) x h (hgs 1 x hx) (hgs 2 h hh) hx hh
  rw [map_add, map_add, hs]
  rw [add_mul, one_mul, mul_add, mul_one]
  rw [hp]
  abel

end BMSZ.Theory.LeviExtension
