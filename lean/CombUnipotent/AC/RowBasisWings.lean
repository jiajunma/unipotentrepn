import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisOpposite

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- The product over the nonzero labels is monic. -/
theorem basis_wings (u : Finset ι) (α : ι → R) (b : ι → ℕ) (s : R) :
    (wings u α b s).Monic := by
  unfold wings
  exact Polynomial.monic_prod_of_monic u (fun i => opposite (s * α i) (b i))
    (fun i _ => basis_opposite (s * α i) (b i))

end BMSZ.AC.TypeA.Row
