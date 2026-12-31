import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitReflect

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The powers of the operator have alternating grades. -/
theorem row_power (h : aeval (-root p) p = 0) (n : ℕ) :
    reflectRow p p h (root p ^ n) = (-1 : AdjoinRoot p) ^ n * root p ^ n := by
  rw [map_pow, row_reflect h, neg_eq_neg_one_mul, mul_pow]

end BMSZ.AC.TypeA.Row
