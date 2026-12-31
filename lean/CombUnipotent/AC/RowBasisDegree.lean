import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisWings
import CombUnipotent.AC.RowBasisWingsDegree

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- The row length is independent of the parameter. -/
theorem basis_degree [Nontrivial R] (u : Finset ι) (α : ι → R) (b : ι → ℕ) (a : ℕ) (s : R) :
    (equation u α b a s).natDegree = a + ∑ i ∈ u, (b i + b i) := by
  unfold equation
  rw [(monic_X_pow a).natDegree_mul (basis_wings u α b s), natDegree_X_pow,
    basis_wings_degree]

end BMSZ.AC.TypeA.Row
