import CombUnipotent.LeviExtension.InducedGradeCorner
import CombUnipotent.LeviExtension.InducedGradeTruncate
import CombUnipotent.LeviExtension.InducedGradeCombine
import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Matrix multiplication realizes the chart group law. -/
theorem radical_matrix_mul (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (x u y v : Matrix κ κ ℂ) (hx : radicalGrade l 1 x) (hu : radicalGrade l 2 u) (hy : radicalGrade l 1 y) (hv : radicalGrade l 2 v)  : radicalMatrix x u * radicalMatrix y v = radicalMatrix (x + y) (u + radicalBracket x y + v) := by
  have hcu : radicalGrade l 2 (radicalCorner x u) :=
    radical_grade_corner l x u hx hu
  have hcv : radicalGrade l 2 (radicalCorner y v) :=
    radical_grade_corner l y v hy hv
  have hmul : (x + radicalCorner x u) * (y + radicalCorner y v) = x * y :=
    radical_grade_truncate l hl x (radicalCorner x u) y (radicalCorner y v) hx hcu hy hcv
  unfold radicalMatrix
  rw [add_mul, one_mul, mul_add, mul_one, hmul, ← radical_corner_combine x u y v]
  abel

end BMSZ.Theory.LeviExtension
