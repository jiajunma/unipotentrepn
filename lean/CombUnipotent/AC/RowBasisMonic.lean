import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisWings

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- The polynomial of the entire relative row is monic. -/
theorem basis_monic (u : Finset ι) (α : ι → R) (b : ι → ℕ) (a : ℕ) (s : R) : (equation u α b a s).Monic := by
  exact (Polynomial.monic_X_pow a).mul (basis_wings u α b s)

end BMSZ.AC.TypeA.Row
