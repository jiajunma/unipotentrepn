import CombUnipotent.LeviExtension.InducedGradeProduct
import CombUnipotent.LeviExtension.InducedGradeSub
import CombUnipotent.LeviExtension.InducedGradeScale
import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The correction has degree two. -/
theorem radical_grade_bracket (l : κ → ℤ) (x y : Matrix κ κ ℂ) (hx : radicalGrade l 1 x) (hy : radicalGrade l 1 y) : radicalGrade l 2 (radicalBracket x y) := by
  have h1 := radical_grade_mul l 1 1 x y hx hy
  have h2 := radical_grade_mul l 1 1 y x hy hx
  have h3 := radical_grade_sub l (1 + 1) (x * y) (y * x) h1 h2
  rw [show (1 : ℤ) + 1 = 2 from by norm_num] at h3
  change radicalGrade l 2 ((2 : ℝ)⁻¹ • (x * y - y * x))
  exact radical_grade_smul l 2 (x * y - y * x) h3 ((2 : ℝ)⁻¹)

end BMSZ.Theory.LeviExtension
