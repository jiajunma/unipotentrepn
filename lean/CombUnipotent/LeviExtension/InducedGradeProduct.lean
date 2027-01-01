import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Matrix multiplication adds grades. -/
theorem radical_grade_mul (l : κ → ℤ) (d e : ℤ) (x y : Matrix κ κ ℂ) (hx : radicalGrade l d x) (hy : radicalGrade l e y)  : radicalGrade l (d + e) (x * y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases h : l i - l k = d
  · rw [hy k j (by omega), mul_zero]
  · rw [hx i k h, zero_mul]

end BMSZ.Theory.LeviExtension
