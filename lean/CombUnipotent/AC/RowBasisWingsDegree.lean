import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisOpposite
import CombUnipotent.AC.RowBasisOppositeDegree

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- Every off-centre pair contributes two equal lengths. -/
theorem basis_wings_degree [Nontrivial R] (u : Finset ι) (α : ι → R) (b : ι → ℕ) (s : R) :
    (wings u α b s).natDegree = ∑ i ∈ u, (b i + b i) := by
  unfold wings
  rw [natDegree_prod_of_monic u (fun i => opposite (s * α i) (b i))
    (fun i _ => basis_opposite _ _)]
  exact Finset.sum_congr rfl (fun i _ => basis_opposite_degree _ _)

end BMSZ.AC.TypeA.Row
