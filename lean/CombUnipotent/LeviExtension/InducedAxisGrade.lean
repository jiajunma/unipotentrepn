import CombUnipotent.LeviExtension.InducedAxisApply
import CombUnipotent.LeviExtension.InducedAxisModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The diagonal action preserves each grade. -/
theorem levi_action_grade (l : κ → ℤ) (d r : Matrix κ κ ℂ) (hd : radicalGrade l 0 d) (hr : radicalGrade l 0 r) (j : ℤ) (x : Matrix κ κ ℂ) (hx : radicalGrade l j x) : radicalGrade l j (leviSandwich d r x) := by
  rw [levi_action_apply]
  have hdx : radicalGrade l (0 + j) (d * x) :=
    radical_grade_mul l 0 j d x hd hx
  have hdxr : radicalGrade l ((0 + j) + 0) (d * x * r) :=
    radical_grade_mul l (0 + j) 0 (d * x) r hdx hr
  simpa only [zero_add, add_zero] using hdxr

end BMSZ.Theory.LeviExtension
