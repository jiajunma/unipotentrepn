import CombUnipotent.AC.RowPath

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- Opposite linear factors give the even quadratic with full multiplicity. -/
theorem row_quadratic (c : R) (n : ℕ) : opposite c n = (X ^ 2 - C c ^ 2) ^ n := by
  unfold opposite primary
  rw [← mul_pow]
  congr 1
  rw [map_neg]
  ring

end BMSZ.AC.TypeA.Row
