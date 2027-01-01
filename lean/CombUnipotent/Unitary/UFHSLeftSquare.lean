import CombUnipotent.Unitary.UFHSTraceFlip
import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Left unitary multiplication preserves the squared norm. -/
theorem hsMatrixSquare_left (X : Matrix I I ℂ) (D : Matrix I I ℂ) (hD : Dᴴ * D = 1) : hsMatrixSquare (D * X) = hsMatrixSquare X := by
  apply Complex.ofReal_injective
  rw [hsMatrixSquare_trace_flip, hsMatrixSquare_trace_flip, Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc Xᴴ Dᴴ D, hD, Matrix.mul_one]

end BMSZ.Theory.Paper.JAMS
