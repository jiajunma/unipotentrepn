import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Real scalar multiplication preserves support. -/
theorem radical_grade_smul (l : κ → ℤ) (d : ℤ) (x : Matrix κ κ ℂ) (hx : radicalGrade l d x) (a : ℝ) : radicalGrade l d (a • x) := by
  intro i j hij
  rw [Matrix.smul_apply, hx i j hij, smul_zero]

end BMSZ.Theory.LeviExtension
