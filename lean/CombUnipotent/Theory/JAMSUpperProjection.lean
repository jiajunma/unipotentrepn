import CombUnipotent.Theory.JAMSUpperEntries

/-! # The projection on the actual diagonal Cartan -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The actual upper triangular matrix projected to its diagonal in the Lie algebra. -/
def upperProjection (f : Family) (n : ℕ) :
    matrixUpper f n →ₗ[ℂ] matrixDiagonal f n where
  toFun x := ⟨⟨Matrix.diagonal (Matrix.diag x.val.val), diagonal_part_mem x.val⟩,
    Matrix.isDiag_diagonal _⟩
  map_add' := by
    intro x y
    apply Subtype.ext
    apply Subtype.ext
    change Matrix.diagonal (Matrix.diag (x.val.val + y.val.val)) = _
    exact (Matrix.diagonal_add (Matrix.diag x.val.val) (Matrix.diag y.val.val)).symm
  map_smul' := by
    intro c x
    apply Subtype.ext
    apply Subtype.ext
    change Matrix.diagonal (Matrix.diag (c • x.val.val)) = _
    exact Matrix.diagonal_smul c (Matrix.diag x.val.val)

end BMSZ.Theory.Paper.JAMS.Family
