import CombUnipotent.LeviExtension.InducedImageSkew
import CombUnipotent.LeviExtension.InducedGradeProduct
import CombUnipotent.LeviExtension.InducedGradeScale
import CombUnipotent.LeviExtension.InducedGradeSub
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The corrected corner belongs to the real skew degree two subspace. -/
theorem radical_upper_corner (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (x h : Matrix κ κ ℂ) (hx : radicalGrade l 1 x) (hh : radicalGrade l 2 h) (hc : C x = x) (hd : C h = h) (hs : s x = -x) (ht : s h + h = x * x) : radicalSlice l 2 C s (h - (2 : ℝ)⁻¹ • (x * x)) := by
  have hx2 : radicalGrade l 2 (x * x) := by
    simpa using radical_grade_mul l 1 1 x x hx hx
  refine ⟨radical_grade_sub l 2 h _ hh
      (radical_grade_smul l 2 (x * x) hx2 ((2 : ℝ)⁻¹)), ?_,
    radical_upper_skew_corner s hS x h hs ht⟩
  rw [map_sub, map_smul, hd, hC x x]
  simp only [hc]

end BMSZ.Theory.LeviExtension
