import CombUnipotent.Unitary.UFHSTrace
import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Read the squared norm in the opposite trace order. -/
theorem hsMatrixSquare_trace_flip (X : Matrix I I ℂ) : (hsMatrixSquare X : ℂ) = (Xᴴ * X).trace := by
  rw [hsMatrixSquare_trace]
  exact Matrix.trace_mul_comm X Xᴴ

end BMSZ.Theory.Paper.JAMS
