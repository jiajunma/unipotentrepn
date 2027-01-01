import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Degree one and degree two intersect at zero. -/
theorem radical_grade_disjoint (l : κ → ℤ) (x : Matrix κ κ ℂ) (hx : radicalGrade l 1 x) (ht : radicalGrade l 2 x) : x = 0 := by
  apply Matrix.ext
  intro i j
  by_cases h : l i - l j = 1
  · apply ht i j
    omega
  · exact hx i j h

end BMSZ.Theory.LeviExtension
