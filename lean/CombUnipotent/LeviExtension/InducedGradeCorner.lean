import CombUnipotent.LeviExtension.InducedGradeProduct
import CombUnipotent.LeviExtension.InducedGradeScale
import CombUnipotent.LeviExtension.InducedGradeAdd
import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Adding the square term leaves the corner in degree two. -/
theorem radical_grade_corner (l : κ → ℤ) (x u : Matrix κ κ ℂ) (hx : radicalGrade l 1 x) (hu : radicalGrade l 2 u) : radicalGrade l 2 (radicalCorner x u) := by
  unfold radicalCorner
  apply radical_grade_add l 2 u ((2 : ℝ)⁻¹ • (x * x)) hu
  apply radical_grade_smul l 2 (x * x) _ ((2 : ℝ)⁻¹)
  simpa using radical_grade_mul l 1 1 x x hx hx

end BMSZ.Theory.LeviExtension
