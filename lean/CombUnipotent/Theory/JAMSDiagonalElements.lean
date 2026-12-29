import CombUnipotent.Theory.JAMSDiagonalModel

/-! # Diagonal membership and separation of all coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem regular_mem_diagonal (f : Family) (n : ℕ) :
    regularDiagonal f n ∈ matrixDiagonal f n := by
  change (Matrix.diagonal (separatingEntry (n := n))).IsDiag
  exact Matrix.isDiag_diagonal _

theorem regular_diagonal_injective (f : Family) (n : ℕ) :
    Function.Injective (fun i ↦ (regularDiagonal f n).val i i) := by
  simpa only [regularDiagonal, Matrix.diagonal_apply_eq] using separating_injective n

theorem matrix_diagonal_abelian (f : Family) (n : ℕ) :
    IsLieAbelian (matrixDiagonal f n) := by
  refine ⟨fun a b ↦ ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change a.val.val * b.val.val - b.val.val * a.val.val = 0
  exact sub_eq_zero.mpr (diagonal_matrices_commute a.property b.property)

theorem mem_matrix_diagonal {f : Family} {n : ℕ} (x : f.Lie n) :
    x ∈ matrixDiagonal f n ↔ x.val.IsDiag := by
  exact Iff.rfl

end BMSZ.Theory.Paper.JAMS.Family
