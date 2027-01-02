import CombUnipotent.LeviExtension.InducedLeviDecompose
import CombUnipotent.LeviExtension.InducedLeviBlock
import CombUnipotent.LeviExtension.InducedLeviForm
import CombUnipotent.LeviExtension.InducedLeviGradeOne
import CombUnipotent.LeviExtension.InducedLeviOwn
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The diagonal of an upper isometry is an isometry. -/
theorem levi_diagonal_isometry (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (p : Matrix κ κ ℂ) (hp : leviSupport l p) (hi : s p * p = 1) : s (leviBlock l 0 p) * (leviBlock l 0 p) = 1 := by
  have h := levi_form_diagonal l hl s hgs (leviBlock l 0 p) (leviBlock l 1 p) (leviBlock l 2 p) (levi_block_grade l 0 p) (levi_block_grade l 1 p) (levi_block_grade l 2 p)
  rw [← levi_support_decomposition l hl p hp, hi, levi_block_own l 0 1 (levi_grade_unit l)] at h
  exact h.symm

end BMSZ.Theory.LeviExtension
