import CombUnipotent.LeviExtension.InducedGradeCorner
import CombUnipotent.LeviExtension.InducedGradeTruncate
import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The truncated logarithm recovers the sum of the coordinates. -/
theorem radical_matrix_log (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (x u : Matrix κ κ ℂ) (hx : radicalGrade l 1 x) (hu : radicalGrade l 2 u)  : radicalMatrix x u - 1 - (2 : ℝ)⁻¹ • ((radicalMatrix x u - 1) * (radicalMatrix x u - 1)) = x + u := by
  have hcorner : radicalGrade l 2 (radicalCorner x u) :=
    radical_grade_corner l x u hx hu
  have hmul :
      (x + radicalCorner x u) * (x + radicalCorner x u) = x * x :=
    radical_grade_truncate l hl x (radicalCorner x u) x (radicalCorner x u)
      hx hcorner hx hcorner
  have hdiff : radicalMatrix x u - 1 = x + radicalCorner x u := by
    simp only [radicalMatrix]
    abel
  simp only [hdiff, hmul]
  simp only [radicalCorner]
  abel

end BMSZ.Theory.LeviExtension
