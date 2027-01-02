import CombUnipotent.LeviExtension.InducedGradeProduct
import CombUnipotent.LeviExtension.InducedGradeCorner
import CombUnipotent.LeviExtension.InducedLeviRead
import CombUnipotent.LeviExtension.InducedImageLinear
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A diagonal reading and the skew part of the remaining factor recover all coordinates. -/
theorem levi_read_factors (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hs : s 1 = 1) (hS : ∀ a b, s (a * b) = s b * s a) (p : Matrix κ κ ℂ) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) (x u : Matrix κ κ ℂ) (hx : radicalSlice l 1 C s x) (hu : radicalSlice l 2 C s u) (hp : p = d * radicalMatrix x u) : (leviBlock l 0 p) = d ∧ (2 : ℝ)⁻¹ • ((s (leviBlock l 0 p) * p) - s (s (leviBlock l 0 p) * p)) = x + u := by
  have hdist : d * radicalMatrix x u = d + (d * x + d * radicalCorner x u) := by
    change d * (1 + (x + radicalCorner x u)) = d + (d * x + d * radicalCorner x u)
    simp only [mul_add, mul_one]
  have hp' : p = d + (d * x + d * radicalCorner x u) := hp.trans hdist
  have hdx : radicalGrade l 1 (d * x) := by
    simpa only [zero_add, add_zero] using
      radical_grade_mul l (0 : ℤ) (1 : ℤ) d x hd.1 hx.1
  have hdc : radicalGrade l 2 (d * radicalCorner x u) := by
    simpa only [zero_add, add_zero] using
      radical_grade_mul l (0 : ℤ) (2 : ℤ) d (radicalCorner x u) hd.1
        (radical_grade_corner l x u hx.1 hu.1)
  have hdiag : leviBlock l 0 (d + (d * x + d * radicalCorner x u)) = d :=
    levi_read_diagonal l d (d * x) (d * radicalCorner x u) hd.1 hdx hdc
  have hread : leviBlock l 0 p = d :=
    (congrArg (leviBlock l 0) hp').trans hdiag
  refine ⟨hread, ?_⟩
  rw [hread, hp]
  simp only [← mul_assoc, hd.2.2, one_mul]
  exact radical_upper_linear_reading l C s hs hS x u hx hu

end BMSZ.Theory.LeviExtension
