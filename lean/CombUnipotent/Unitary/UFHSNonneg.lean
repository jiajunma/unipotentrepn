import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Nonnegativity of the squared matrix norm. -/
theorem hsMatrixSquare_nonneg (X : Matrix I I ℂ) : 0 ≤ hsMatrixSquare X := by
  unfold hsMatrixSquare
  exact sq_nonneg ‖X‖

end BMSZ.Theory.Paper.JAMS
