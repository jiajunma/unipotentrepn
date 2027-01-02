import CombUnipotent.LeviExtension.InducedGradeProduct
import CombUnipotent.LeviExtension.InducedGradeAdd
import CombUnipotent.LeviExtension.InducedLeviRead
import CombUnipotent.LeviExtension.InducedLeviExpand
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The diagonal reading of the form product is the diagonal form product. -/
theorem levi_form_diagonal (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (d x h : Matrix κ κ ℂ) (hd : radicalGrade l 0 d) (hx : radicalGrade l 1 x) (hh : radicalGrade l 2 h) : leviBlock l 0 (s (d + (x + h)) * (d + (x + h))) = s d * d := by
  rw [levi_form_expansion l hl s hgs d x h hd hx hh]
  apply levi_read_diagonal
  · exact radical_grade_mul l 0 0 (s d) d (hgs 0 d hd) hd
  · apply radical_grade_add
    · exact radical_grade_mul l 0 1 (s d) x (hgs 0 d hd) hx
    · exact radical_grade_mul l 1 0 (s x) d (hgs 1 x hx) hd
  · apply radical_grade_add
    · apply radical_grade_add
      · exact radical_grade_mul l 0 2 (s d) h (hgs 0 d hd) hh
      · exact radical_grade_mul l 2 0 (s h) d (hgs 2 h hh) hd
    · exact radical_grade_mul l 1 1 (s x) x (hgs 1 x hx) hx

end BMSZ.Theory.LeviExtension
