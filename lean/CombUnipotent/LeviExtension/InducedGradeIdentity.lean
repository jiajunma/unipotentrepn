import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The origin gives the identity matrix. -/
theorem radical_matrix_zero (I : Type) [Fintype I] [DecidableEq I] : radicalMatrix (0 : Matrix I I ℂ) 0 = 1 := by
  simp [radicalMatrix, radicalCorner]

end BMSZ.Theory.LeviExtension
