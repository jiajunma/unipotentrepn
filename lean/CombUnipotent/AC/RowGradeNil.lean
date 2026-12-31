import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowGradeRoots
import CombUnipotent.AC.RowSplitSplit

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The residual operator has order at most the residual length. -/
theorem grade_nil (h : IsCoprime (X ^ a : R[X]) q) (e : AdjoinRoot ((X : R[X]) ^ a * q))
    (he : splitRow (X ^ a) q e = (1, 0)) :
    root ((X : R[X]) ^ a * q) ^ a * e = 0 := by
  apply (row_split h).1
  rw [map_zero, grade_roots e he a]
  apply Prod.ext
  · change (AdjoinRoot.mk (X ^ a) X) ^ a = 0
    rw [← map_pow, AdjoinRoot.mk_self]
  · rfl

end BMSZ.AC.TypeA.Row
