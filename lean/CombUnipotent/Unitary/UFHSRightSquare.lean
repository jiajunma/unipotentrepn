import CombUnipotent.Unitary.UFHSTrace
import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Right unitary multiplication preserves the squared norm. -/
theorem hsMatrixSquare_right (X : Matrix I I ℂ) (D : Matrix I I ℂ) (hD : D * Dᴴ = 1) : hsMatrixSquare (X * D) = hsMatrixSquare X := by
  apply Complex.ofReal_injective
  rw [hsMatrixSquare_trace (X * D), hsMatrixSquare_trace X, Matrix.conjTranspose_mul]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc X D Dᴴ, hD, mul_one]

end BMSZ.Theory.Paper.JAMS
