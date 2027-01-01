import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The squared norm as a complex trace. -/
theorem hsMatrixSquare_trace (X : Matrix I I ℂ) : (hsMatrixSquare X : ℂ) = (X * Xᴴ).trace := by
  change ((‖X‖ ^ 2 : ℝ) : ℂ) = (X * Xᴴ).trace
  rw [Complex.ofReal_pow]
  exact Matrix.frobenius_norm_sq_eq_trace X

end BMSZ.Theory.Paper.JAMS
