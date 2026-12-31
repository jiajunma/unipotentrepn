import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitBezout
import CombUnipotent.AC.RowSplitPair

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The second summand lifts independently. -/
theorem row_right (h : IsCoprime p q) (z : AdjoinRoot q) :
    ∃ w, splitRow p q w = (0, z) := by
  obtain ⟨x, y, he⟩ := h
  refine AdjoinRoot.induction_on q z (fun t => ?_)
  refine ⟨(1 - mk (p * q) (y * q)) * mk (p * q) t, ?_⟩
  rw [map_mul, map_sub, map_one, row_bezout x y he, row_pair p q t]
  apply Prod.ext <;> simp

end BMSZ.AC.TypeA.Row
