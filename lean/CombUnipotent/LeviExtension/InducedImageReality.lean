import CombUnipotent.LeviExtension.InducedGradeSplit
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Reality separates into the two off-diagonal grades. -/
theorem radical_upper_reality (l : κ → ℤ) (C : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hgC : ∀ d x, radicalGrade l d x → radicalGrade l d (C x)) (x h : Matrix κ κ ℂ) (hx : radicalGrade l 1 x) (hh : radicalGrade l 2 h) (hr : C (1 + (x + h)) = 1 + (x + h)) : C x = x ∧ C h = h := by
  rw [map_add, map_add, hc] at hr
  exact radical_grade_unique l (C x) (C h) x h (hgC 1 x hx) (hgC 2 h hh) hx hh (add_left_cancel hr)

end BMSZ.Theory.LeviExtension
