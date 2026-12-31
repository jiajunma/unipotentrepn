import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitRoot

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The powers on the lift have zero second residue. -/
theorem grade_roots (e : AdjoinRoot (p * q)) (he : splitRow p q e = (1, 0)) (i : ℕ) :
    splitRow p q (root (p * q) ^ i * e) = (root p ^ i, 0) := by
  rw [map_mul, map_pow, row_root, he]
  simp

end BMSZ.AC.TypeA.Row
