import CombUnipotent.LeviExtension.InducedLeviDecompose
import CombUnipotent.LeviExtension.InducedLeviRead
import CombUnipotent.LeviExtension.InducedLeviBlock
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The diagonal of an upper real matrix is real. -/
theorem levi_diagonal_real (l : κ → ℤ) (hl : ∀ i, -1 ≤ l i ∧ l i ≤ 1) (C : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hgC : ∀ j x, radicalGrade l j x → radicalGrade l j (C x)) (p : Matrix κ κ ℂ) (hp : leviSupport l p) (hr : C p = p) : C (leviBlock l 0 p) = (leviBlock l 0 p) := by
  have h := levi_support_decomposition l hl p hp
  have hC : C (leviBlock l 0 p) + (C (leviBlock l 1 p) + C (leviBlock l 2 p)) = p := by
    have h' := congrArg C h
    simpa only [map_add, hr] using h'.symm
  have hread := congrArg (leviBlock l 0) hC
  rw [levi_read_diagonal l (C (leviBlock l 0 p)) (C (leviBlock l 1 p))
    (C (leviBlock l 2 p))
    (hgC 0 _ (levi_block_grade l 0 p))
    (hgC 1 _ (levi_block_grade l 1 p))
    (hgC 2 _ (levi_block_grade l 2 p))] at hread
  exact hread

end BMSZ.Theory.LeviExtension
