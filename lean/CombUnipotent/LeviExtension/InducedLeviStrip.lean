import CombUnipotent.LeviExtension.InducedGradeProduct
import CombUnipotent.LeviExtension.InducedLeviDiagonal
import CombUnipotent.LeviExtension.InducedLeviDecompose
import CombUnipotent.LeviExtension.InducedLeviBlock
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Removing the diagonal leaves a unit diagonal and two strict grades. -/
theorem levi_strip_diagonal (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hgC : ∀ j x, radicalGrade l j x → radicalGrade l j (C x)) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (p : Matrix κ κ ℂ) (hp : leviParabolic l C s p) : ∃ x h, radicalGrade l 1 x ∧ radicalGrade l 2 h ∧ s (leviBlock l 0 p) * p = 1 + (x + h) := by
  have hd := levi_diagonal l hl C s hgC hgs p hp
  refine ⟨s (leviBlock l 0 p) * leviBlock l 1 p,
    s (leviBlock l 0 p) * leviBlock l 2 p, ?_, ?_, ?_⟩
  · simpa only [zero_add] using
      radical_grade_mul l 0 1 _ _ (hgs 0 _ hd.1) (levi_block_grade l 1 p)
  · simpa only [zero_add] using
      radical_grade_mul l 0 2 _ _ (hgs 0 _ hd.1) (levi_block_grade l 2 p)
  · have hdecomp := congrArg (fun z => s (leviBlock l 0 p) * z)
      (levi_support_decomposition l hl p hp.1)
    simpa only [mul_add, hd.2.2] using hdecomp

end BMSZ.Theory.LeviExtension
