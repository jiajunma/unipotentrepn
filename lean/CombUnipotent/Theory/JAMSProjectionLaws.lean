import CombUnipotent.Theory.JAMSUpperProjection

/-! # The diagonal projection fixes the Cartan and kills brackets -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem upperProjection_fixes {f : Family} {n : ℕ} (x : matrixDiagonal f n) :
    upperProjection f n ⟨x.val, diagonal_le_upper f n x.property⟩ = x := by
  apply Subtype.ext
  apply Subtype.ext
  change Matrix.diagonal (Matrix.diag x.val.val) = x.val.val
  exact Matrix.IsDiag.diagonal_diag ((mem_matrix_diagonal x.val).mp x.property)

theorem upperProjection_diag {f : Family} {n : ℕ} (x : matrixUpper f n) (i : Fin n) :
    (upperProjection f n x).val.val i i = x.val.val i i := by
  change Matrix.diagonal (Matrix.diag x.val.val) i i = x.val.val i i
  rw [Matrix.diagonal_apply_eq, Matrix.diag_apply]

end BMSZ.Theory.Paper.JAMS.Family
