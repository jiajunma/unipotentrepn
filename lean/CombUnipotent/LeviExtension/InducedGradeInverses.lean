import CombUnipotent.LeviExtension.InducedGradeMultiply
import CombUnipotent.LeviExtension.InducedGradeNegative
import CombUnipotent.LeviExtension.InducedGradeScale
import CombUnipotent.LeviExtension.InducedGradeIdentity
import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Negation gives the two inverse identities. -/
theorem radical_matrix_inverses (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (x u : Matrix κ κ ℂ) (hx : radicalGrade l 1 x) (hu : radicalGrade l 2 u)  : radicalMatrix x u * radicalMatrix (-x) (-u) = 1 ∧ radicalMatrix (-x) (-u) * radicalMatrix x u = 1 := by
  have hnx : radicalGrade l 1 (-x) := by
    simpa using radical_grade_smul l 1 x hx (-1 : ℝ)
  have hnu : radicalGrade l 2 (-u) := by
    simpa using radical_grade_smul l 2 u hu (-1 : ℝ)
  constructor
  · rw [radical_matrix_mul l hl x u (-x) (-u) hx hu hnx hnu,
      (radical_bracket_negative x).1]
    simp [radical_matrix_zero]
  · rw [radical_matrix_mul l hl (-x) (-u) x u hnx hnu hx hu,
      (radical_bracket_negative x).2]
    simp [radical_matrix_zero]

end BMSZ.Theory.LeviExtension
