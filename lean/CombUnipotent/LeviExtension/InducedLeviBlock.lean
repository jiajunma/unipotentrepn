import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A block reading is supported on the selected grade. -/
theorem levi_block_grade (l : κ → ℤ) (j : ℤ) (p : Matrix κ κ ℂ) : radicalGrade l j (leviBlock l j p) := by
  intro i k hik
  change (if l i - l k = j then p i k else 0) = 0
  exact if_neg hik

end BMSZ.Theory.LeviExtension
