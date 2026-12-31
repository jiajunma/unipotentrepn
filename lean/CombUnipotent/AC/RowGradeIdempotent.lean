import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitSplit

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The lift is idempotent in the full nonreduced algebra. -/
theorem grade_idempotent (h : IsCoprime p q) (e : AdjoinRoot (p * q))
    (he : splitRow p q e = (1, 0)) : e * e = e := by
  apply (row_split h).1
  rw [map_mul, he]
  simp

end BMSZ.AC.TypeA.Row
