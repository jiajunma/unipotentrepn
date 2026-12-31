import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitSquare

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The grading acts involutively on the full algebra. -/
theorem row_involution (h : aeval (-root p) p = 0) : Function.Involutive (reflectRow p p h) := by
  intro z
  have hz := DFunLike.congr_fun (row_square (p := p) (q := p) h h) z
  simpa using hz

end BMSZ.AC.TypeA.Row
