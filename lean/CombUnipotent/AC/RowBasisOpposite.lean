import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisPrimary

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- An opposite pair is monic even for zero multiplicity. -/
theorem basis_opposite (c : R) (n : ℕ) : (opposite c n).Monic := by
  unfold opposite
  exact (basis_primary c n).mul (basis_primary (-c) n)

end BMSZ.AC.TypeA.Row
