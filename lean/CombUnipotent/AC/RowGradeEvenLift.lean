import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitSplit
import CombUnipotent.AC.RowSplitGraded

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The Chinese remainder projector is even. -/
theorem grade_even_lift (h : IsCoprime p q) (hp : aeval (-root p) p = 0) (hq : aeval (-root q) q = 0) (hf : aeval (-root (p * q)) (p * q) = 0) (e : AdjoinRoot (p * q)) (he : splitRow p q e = (1, 0)) :
    reflectRow (p * q) (p * q) hf e = e := by
  apply (row_split h).1
  rw [row_graded hp hq hf e, he]
  simp

end BMSZ.AC.TypeA.Row
