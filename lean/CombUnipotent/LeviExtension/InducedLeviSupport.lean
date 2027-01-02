import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The three grades together have upper support. -/
theorem levi_support_of_grades (l : κ → ℤ) (d x h : Matrix κ κ ℂ) (hd : radicalGrade l 0 d) (hx : radicalGrade l 1 x) (hh : radicalGrade l 2 h) : leviSupport l (d + (x + h)) := by
  intro i j hij
  have h0 : l i - l j ≠ 0 := by omega
  have h1 : l i - l j ≠ 1 := by omega
  have h2 : l i - l j ≠ 2 := by omega
  simp only [Matrix.add_apply, hd i j h0, hx i j h1, hh i j h2, zero_add]

end BMSZ.Theory.LeviExtension
