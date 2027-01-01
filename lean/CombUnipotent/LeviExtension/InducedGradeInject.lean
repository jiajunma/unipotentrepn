import CombUnipotent.LeviExtension.InducedGradeLog
import CombUnipotent.LeviExtension.InducedGradeSplit
import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The chart recovers both coordinates. -/
theorem radical_matrix_injective (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (x u y v : Matrix κ κ ℂ) (hx : radicalGrade l 1 x) (hu : radicalGrade l 2 u) (hy : radicalGrade l 1 y) (hv : radicalGrade l 2 v) (he : radicalMatrix x u = radicalMatrix y v) : x = y ∧ u = v := by
  apply radical_grade_unique l x u y v hx hu hy hv
  rw [← radical_matrix_log l hl x u hx hu,
    ← radical_matrix_log l hl y v hy hv, he]

end BMSZ.Theory.LeviExtension
