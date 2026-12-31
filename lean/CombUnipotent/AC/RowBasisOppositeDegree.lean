import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisPrimary
import CombUnipotent.AC.RowBasisPrimaryDegree

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- Opposite multiplicities add without cancellation. -/
theorem basis_opposite_degree [Nontrivial R] (c : R) (n : ℕ) : (opposite c n).natDegree = n + n := by
  unfold opposite
  rw [(basis_primary c n).natDegree_mul (basis_primary (-c) n),
    basis_primary_degree c n, basis_primary_degree (-c) n]

end BMSZ.AC.TypeA.Row
