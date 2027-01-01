import CombUnipotent.LeviExtension.InducedGradeFirst
import CombUnipotent.LeviExtension.InducedGradeLast
import CombUnipotent.LeviExtension.InducedGradeTop
import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Only the product of the first coordinates survives. -/
theorem radical_grade_truncate (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (x u y v : Matrix κ κ ℂ) (hx : radicalGrade l 1 x) (hu : radicalGrade l 2 u) (hy : radicalGrade l 1 y) (hv : radicalGrade l 2 v) : (x + u) * (y + v) = x * y := by
  have hxv : x * v = 0 := radical_grade_zero_12 l hl x v hx hv
  have huy : u * y = 0 := radical_grade_zero_21 l hl u y hu hy
  have huv : u * v = 0 := radical_grade_zero_22 l hl u v hu hv
  simp only [add_mul, mul_add, hxv, huy, huv, add_zero, zero_add]

end BMSZ.Theory.LeviExtension
