import CombUnipotent.LeviExtension.InducedGradeProduct
import CombUnipotent.LeviExtension.InducedGradeHigh
import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The product of degrees 2 and 1 vanishes. -/
theorem radical_grade_zero_21
    (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1)
    (x y : Matrix κ κ ℂ) (hx : radicalGrade l 2 x)
    (hy : radicalGrade l 1 y) : x * y = 0 := by
  have hxy : radicalGrade l (2 + 1) (x * y) :=
    radical_grade_mul l 2 1 x y hx hy
  exact radical_grade_high l hl (2 + 1) (by omega) (x * y) hxy

end BMSZ.Theory.LeviExtension
