import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitCentral

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- Simultaneous coprimality for an opposite pair. -/
theorem row_away (h : IsUnit c) (a n : ℕ) : IsCoprime (X ^ a : R[X]) (opposite c n) := by
  rw [opposite]
  exact (row_central h a n).mul_right (row_central h.neg a n)

end BMSZ.AC.TypeA.Row
