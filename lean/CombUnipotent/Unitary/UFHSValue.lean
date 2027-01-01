import CombUnipotent.Unitary.UFHSIdentity
import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The value of the defining height at the identity. -/
theorem definingMatrixHeight_one (R : G →* Matrix I I ℂ) : definingMatrixHeight R 1 = 1 + 2 * (Fintype.card I : ℝ) := by
  simp only [definingMatrixHeight, inv_one, map_one, hsMatrixSquare_identity]
  ring

end BMSZ.Theory.Paper.JAMS
