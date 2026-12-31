import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitPrimary

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- A primary factor away from zero is coprime to the residual power. -/
theorem row_central (h : IsUnit c) (a n : ℕ) : IsCoprime (X ^ a : R[X]) (primary c n) := by
  have h' := row_primary (c := (0 : R)) (d := c) (by rw [zero_sub]; exact h.neg) a n
  have h0 : primary (0 : R) a = (X : R[X]) ^ a := by
    simp only [primary, C_0, sub_zero]
  rwa [h0] at h'

end BMSZ.AC.TypeA.Row
