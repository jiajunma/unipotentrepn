import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitAway

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The zero primary separates from every noncentral block. -/
theorem row_wing (h : ∀ i ∈ u, IsUnit (s * α i)) (a : ℕ) (b : ι → ℕ) :
    IsCoprime (X ^ a : R[X]) (wings u α b s) := by
  unfold wings
  exact IsCoprime.prod_right_iff.mpr fun i hi => row_away (h i hi) a (b i)

end BMSZ.AC.TypeA.Row
