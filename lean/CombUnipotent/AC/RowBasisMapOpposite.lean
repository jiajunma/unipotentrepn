import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisMapPrimary

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- The two primary factors stay paired after changing coefficients. -/
theorem basis_map_opposite (φ : R →+* S) (c : R) (n : ℕ) :
    (opposite c n).map φ = opposite (φ c) n := by
  simp only [opposite, Polynomial.map_mul, basis_map_primary, map_neg]

end BMSZ.AC.TypeA.Row
