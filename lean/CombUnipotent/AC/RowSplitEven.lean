import CombUnipotent.AC.RowPath
import CombUnipotent.AC.RowSplitQuadratic

noncomputable section
namespace BMSZ.AC.TypeA.Row
open Polynomial AdjoinRoot

variable {R ι : Type} [CommRing R] {p q t : R[X]} {a m n : ℕ} {s c d : R}
    {u : Finset ι} {α : ι → R} {b : ι → ℕ}

/-- The noncentral block is unchanged by negating the chain operator. -/
theorem row_even (c : R) (n : ℕ) : (opposite c n).comp (-X) = opposite c n := by
  conv_lhs =>
    rw [row_quadratic c n, Polynomial.comp_eq_aeval]
  conv_rhs => rw [row_quadratic c n]
  simp only [map_pow, map_sub, aeval_X, aeval_C, Polynomial.algebraMap_eq, neg_sq]

end BMSZ.AC.TypeA.Row
