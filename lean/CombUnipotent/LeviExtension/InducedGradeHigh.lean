import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Degrees above the corner vanish. -/
theorem radical_grade_high (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (d : ℤ) (hd : 2 < d) (x : Matrix κ κ ℂ) (hx : radicalGrade l d x) : x = 0 := by
  apply Matrix.ext
  intro i j
  have hi := hl i
  have hj := hl j
  exact hx i j (by omega)

end BMSZ.Theory.LeviExtension
