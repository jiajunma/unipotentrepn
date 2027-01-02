import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A block reading fixes matrices of that grade. -/
theorem levi_block_own (l : κ → ℤ) (j : ℤ) (p : Matrix κ κ ℂ) (hp : radicalGrade l j p) : leviBlock l j p = p := by
  classical
  apply Matrix.ext
  intro i k
  by_cases h : l i - l k = j
  · simp [leviBlock, h]
  · simp [leviBlock, h, hp i k h]

end BMSZ.Theory.LeviExtension
