import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitReflect

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- Multiplication by the chain operator reverses the grading. -/
theorem row_odd (h : aeval (-root p) p = 0) (z : AdjoinRoot p) :
    reflectRow p p h (root p * z) = -(root p * reflectRow p p h z) := by
  rw [map_mul, row_reflect h, neg_mul]

end BMSZ.AC.TypeA.Row
