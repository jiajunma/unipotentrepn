import CombUnipotent.Unitary.UFHSNonneg
import CombUnipotent.Unitary.UFHSProduct
import CombUnipotent.Unitary.UFHSScalar
import CombUnipotent.Unitary.UFHSModel

local notation "mul_inv_rev" => _root_.mul_inv_rev

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Submultiplicativity of the defining height on the original group. -/
theorem definingMatrixHeight_mul_le (R : G →* Matrix I I ℂ) (g h : G) : definingMatrixHeight R (g * h) ≤ definingMatrixHeight R g * definingMatrixHeight R h := by
  simp only [definingMatrixHeight, map_mul, mul_inv_rev]
  refine le_trans (add_le_add (add_le_add le_rfl (hsMatrixSquare_mul_le (R g) (R h))) (hsMatrixSquare_mul_le (R h⁻¹) (R g⁻¹))) ?_
  exact defining_height_arithmetic (hsMatrixSquare (R g)) (hsMatrixSquare (R g⁻¹)) (hsMatrixSquare (R h)) (hsMatrixSquare (R h⁻¹)) (hsMatrixSquare_nonneg (R g)) (hsMatrixSquare_nonneg (R g⁻¹)) (hsMatrixSquare_nonneg (R h)) (hsMatrixSquare_nonneg (R h⁻¹))

end BMSZ.Theory.Paper.JAMS
