import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Inversion symmetry of the defining height. -/
theorem definingMatrixHeight_inv (R : G →* Matrix I I ℂ) (g : G) : definingMatrixHeight R g⁻¹ = definingMatrixHeight R g := by
  simp only [definingMatrixHeight, inv_inv]
  exact add_right_comm _ _ _

end BMSZ.Theory.Paper.JAMS
