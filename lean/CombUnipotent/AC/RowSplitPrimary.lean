import CombUnipotent.AC.RowPath

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- Powers of distinct linear factors are coprime when the difference is a unit. -/
theorem row_primary (h : IsUnit (c - d)) (m n : ℕ) : IsCoprime (primary c m) (primary d n) := by
  unfold primary
  exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub h).pow

end BMSZ.AC.TypeA.Row
