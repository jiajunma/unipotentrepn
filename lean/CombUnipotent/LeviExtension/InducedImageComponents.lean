import CombUnipotent.LeviExtension.InducedImageExpand
import CombUnipotent.LeviExtension.InducedGradeZero
import CombUnipotent.LeviExtension.InducedGradeAdd
import CombUnipotent.LeviExtension.InducedGradeProduct
import CombUnipotent.LeviExtension.InducedGradeSplit
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The grade one part is skew and the symmetric corner is determined. -/
theorem radical_upper_components (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hs : s 1 = 1) (hgs : ∀ d x, radicalGrade l d x → radicalGrade l d (s x)) (x h : Matrix κ κ ℂ) (hx : radicalGrade l 1 x) (hh : radicalGrade l 2 h) (hi : s (1 + (x + h)) * (1 + (x + h)) = 1)  : s x = -x ∧ s h + h = x * x := by
  rw [radical_upper_product l hl s hs hgs x h hx hh] at hi
  have hsum : (s x + x) + (s h + h + s x * x) = 0 := by
    apply add_left_cancel (a := (1 : Matrix κ κ ℂ))
    simpa using hi
  have hgrade1 : radicalGrade l 1 (s x + x) :=
    radical_grade_add l 1 (s x) x (hgs 1 x hx) hx
  have hgrade2s : radicalGrade l 2 (s h + h) :=
    radical_grade_add l 2 (s h) h (hgs 2 h hh) hh
  have hgradexx : radicalGrade l 2 (s x * x) :=
    radical_grade_mul l 1 1 (s x) x (hgs 1 x hx) hx
  have hgrade2 : radicalGrade l 2 (s h + h + s x * x) :=
    radical_grade_add l 2 _ _ hgrade2s hgradexx
  obtain ⟨h1, h2⟩ :=
    radical_grade_unique l (s x + x) (s h + h + s x * x) 0 0
      hgrade1 hgrade2 (radical_grade_zero l 1) (radical_grade_zero l 2)
      (by simpa using hsum)
  constructor
  · exact (eq_neg_iff_add_eq_zero).mpr h1
  · have hsx : s x = -x := (eq_neg_iff_add_eq_zero).mpr h1
    rw [hsx, neg_mul, ← sub_eq_add_neg] at h2
    exact sub_eq_zero.mp h2

end BMSZ.Theory.LeviExtension
