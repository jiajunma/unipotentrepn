import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitEven

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The product of all noncentral blocks is unchanged under reflection. -/
theorem row_reflection (u : Finset ι) (α : ι → R) (b : ι → ℕ) (s : R) : (wings u α b s).comp (-X) = wings u α b s := by
  simp only [wings, Polynomial.prod_comp]
  exact Finset.prod_congr rfl fun i _ => row_even (s * α i) (b i)

end BMSZ.AC.TypeA.Row
