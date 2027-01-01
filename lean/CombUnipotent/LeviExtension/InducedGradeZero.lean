import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Zero has every degree. -/
theorem radical_grade_zero (l : κ → ℤ) (d : ℤ) : radicalGrade l d 0 := by
  intro i j _
  simp only [Matrix.zero_apply]

end BMSZ.Theory.LeviExtension
