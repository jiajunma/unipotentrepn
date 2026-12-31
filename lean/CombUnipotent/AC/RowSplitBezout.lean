import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitPair

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- A Bezout relation gives the projector to the first component. -/
theorem row_bezout (x y : R[X]) (he : x * p + y * q = 1) :
    splitRow p q (mk (p * q) (y * q)) = (1, 0) := by
  rw [row_pair]
  refine Prod.ext ?_ ?_
  · change mk p (y * q) = 1
    have h := congrArg (mk p) he
    simpa using h
  · change mk q (y * q) = 0
    rw [AdjoinRoot.mk_eq_zero]
    exact dvd_mul_left q y

end BMSZ.AC.TypeA.Row
