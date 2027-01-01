import CombUnipotent.Unitary.UFHSNonneg
import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The defining height is at least one. -/
theorem definingMatrixHeight_one_le (R : G →* Matrix I I ℂ) (g : G) :
    1 ≤ definingMatrixHeight R g := by
  unfold definingMatrixHeight
  exact le_trans (le_add_of_nonneg_right (hsMatrixSquare_nonneg (R g)))
    (le_add_of_nonneg_right (hsMatrixSquare_nonneg (R g⁻¹)))

end BMSZ.Theory.Paper.JAMS
