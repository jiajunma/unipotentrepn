import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- A primary factor has exactly its prescribed degree. -/
theorem basis_primary_degree [Nontrivial R] (c : R) (n : ℕ) : (primary c n).natDegree = n := by
  change ((X - C c) ^ n).natDegree = n
  rw [(monic_X_sub_C c).natDegree_pow n, natDegree_X_sub_C c, Nat.mul_one]

end BMSZ.AC.TypeA.Row
