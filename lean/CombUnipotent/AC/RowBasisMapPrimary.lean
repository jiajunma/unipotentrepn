import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- A change of coefficients preserves the specified root and multiplicity. -/
theorem basis_map_primary (φ : R →+* S) (c : R) (n : ℕ) :
    (primary c n).map φ = primary (φ c) n := by
  unfold primary
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

end BMSZ.AC.TypeA.Row
