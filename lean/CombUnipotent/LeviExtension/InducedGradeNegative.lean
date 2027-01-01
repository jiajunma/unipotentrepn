import CombUnipotent.LeviExtension.InducedGradeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Opposite inputs have zero correction. -/
theorem radical_bracket_negative (x : Matrix κ κ ℂ) : radicalBracket x (-x) = 0 ∧ radicalBracket (-x) x = 0 := by
  constructor <;> simp [radicalBracket, mul_neg, neg_mul]

end BMSZ.Theory.LeviExtension
