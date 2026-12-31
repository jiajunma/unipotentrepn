import Mathlib.Algebra.Polynomial.BigOperators
import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowBasisMapOpposite

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}
variable {S : Type} [CommRing S]

/-- Off-centre specialization commutes with a finite product. -/
theorem basis_map_wings (φ : R →+* S) (u : Finset ι) (α : ι → R) (b : ι → ℕ) (s : R) :
    (wings u α b s).map φ = wings u (φ ∘ α) b (φ s) := by
  classical
  simp only [wings, Polynomial.map_prod]
  refine Finset.prod_congr rfl ?_
  intro i hi
  rw [basis_map_opposite, _root_.map_mul]
  rfl

end BMSZ.AC.TypeA.Row
