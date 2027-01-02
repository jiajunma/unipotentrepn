import CombUnipotent.LeviExtension.InducedGradeTruncate
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The strict part contributes one quadratic term to the form equation. -/
theorem levi_form_expansion (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (d x h : Matrix κ κ ℂ) (hd : radicalGrade l 0 d) (hx : radicalGrade l 1 x) (hh : radicalGrade l 2 h) : s (d + (x + h)) * (d + (x + h)) = s d * d + ((s d * x + s x * d) + (s d * h + s h * d + s x * x)) := by
  have htr : (s x + s h) * (x + h) = s x * x :=
    radical_grade_truncate l hl (s x) (s h) x h (hgs 1 x hx) (hgs 2 h hh) hx hh
  simp only [map_add]
  calc
    (s d + (s x + s h)) * (d + (x + h)) =
        s d * d + s d * (x + h) + ((s x + s h) * d + (s x + s h) * (x + h)) := by
      simp only [add_mul, mul_add]
      abel
    _ = s d * d + ((s d * x + s x * d) + (s d * h + s h * d + s x * x)) := by
      rw [htr]
      simp only [mul_add, add_mul]
      abel

end BMSZ.Theory.LeviExtension
