import CombUnipotent.Unitary.UFHSTrace
import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The squared norm at the identity, including size zero. -/
theorem hsMatrixSquare_identity (ι : Type) [Fintype ι] [DecidableEq ι] : hsMatrixSquare (1 : Matrix ι ι ℂ) = (Fintype.card ι : ℝ) := by
  apply Complex.ofReal_injective
  rw [hsMatrixSquare_trace, Matrix.conjTranspose_one, one_mul, Matrix.trace_one,
    Complex.ofReal_natCast]

end BMSZ.Theory.Paper.JAMS
