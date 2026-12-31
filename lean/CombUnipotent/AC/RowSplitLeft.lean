import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitBezout
import CombUnipotent.AC.RowSplitPair

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The first summand lifts independently. -/
theorem row_left (h : IsCoprime p q) (z : AdjoinRoot p) : ∃ w, splitRow p q w = (z, 0) := by
  rcases h with ⟨x, y, he⟩
  refine AdjoinRoot.induction_on p z (fun t => ?_)
  refine ⟨mk (p * q) (y * q) * mk (p * q) t, ?_⟩
  rw [map_mul, row_bezout x y he, row_pair p q t]
  simp

end BMSZ.AC.TypeA.Row
