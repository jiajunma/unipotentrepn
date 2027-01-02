import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The identity has degree zero. -/
theorem levi_grade_unit (l : κ → ℤ) : radicalGrade l 0 (1 : Matrix κ κ ℂ) := by
  intro i j h
  have hij : i ≠ j := by
    intro hij
    subst j
    exact h (sub_self (l i))
  rw [Matrix.one_apply, if_neg hij]

end BMSZ.Theory.LeviExtension
