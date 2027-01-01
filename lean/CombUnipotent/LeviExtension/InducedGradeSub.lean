import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A difference stays in its degree. -/
theorem radical_grade_sub (l : κ → ℤ) (d : ℤ) (x y : Matrix κ κ ℂ) (hx : radicalGrade l d x) (hy : radicalGrade l d y) : radicalGrade l d (x - y) := by
  intro i j h
  rw [Matrix.sub_apply, hx i j h, hy i j h, sub_zero]

end BMSZ.Theory.LeviExtension
