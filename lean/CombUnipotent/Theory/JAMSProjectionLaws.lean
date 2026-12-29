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

theorem upperProjection_bracket {f : Family} {n : ℕ} (x y : matrixUpper f n) :
    upperProjection f n ⁅x, y⁆ = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  change Matrix.diagonal (Matrix.diag (⁅x.val, y.val⁆ : f.Lie n).val) = 0
  rw [upper_bracket_diagonal x y]
  exact Matrix.diagonal_zero

theorem upperProjection_kernel {f : Family} {n : ℕ} (x : matrixUpper f n) :
    upperProjection f n x = 0 ↔ ∀ i : Fin n, x.val.val i i = 0 := by
  constructor
  · intro h i
    have hi := congrArg (fun d : matrixDiagonal f n ↦ d.val.val i i) h
    change Matrix.diagonal (Matrix.diag x.val.val) i i = 0 at hi
    rw [Matrix.diagonal_apply_eq] at hi
    exact hi
  · intro h
    apply Subtype.ext
    apply Subtype.ext
    change Matrix.diagonal (Matrix.diag x.val.val) = 0
    have hdiag : Matrix.diag x.val.val = 0 := by
      funext i
      exact h i
    rw [hdiag]
    exact Matrix.diagonal_zero

end BMSZ.Theory.Paper.JAMS.Family
