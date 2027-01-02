import CombUnipotent.LeviExtension.InducedGradeProduct
import CombUnipotent.LeviExtension.InducedLeviRead
import CombUnipotent.LeviExtension.InducedLeviSupport
import CombUnipotent.LeviExtension.InducedLeviModel
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The product has upper support and diagonal reading equal to its diagonal factor. -/
theorem levi_diagonal_product_grades (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) (y : Matrix κ κ ℂ) (hy : radicalUpper l C s y) : leviSupport l (d * y) ∧ leviBlock l 0 (d * y) = d := by
  rcases hy.1 with ⟨x, h, hx, hh, he⟩
  have hdx : radicalGrade l 1 (d * x) := by
    simpa only [zero_add] using radical_grade_mul l 0 1 d x hd.1 hx
  have hdh : radicalGrade l 2 (d * h) := by
    simpa only [zero_add] using radical_grade_mul l 0 2 d h hd.1 hh
  have heq : d * y = d + (d * x + d * h) := by
    calc
      d * y = d * (1 + (x + h)) := by rw [he]
      _ = d * 1 + d * (x + h) := mul_add ..
      _ = d + (d * x + d * h) := by rw [mul_one, mul_add]
  constructor
  · rw [heq]
    exact levi_support_of_grades l d (d * x) (d * h) hd.1 hdx hdh
  · rw [heq]
    exact levi_read_diagonal l d (d * x) (d * h) hd.1 hdx hdh

end BMSZ.Theory.LeviExtension
