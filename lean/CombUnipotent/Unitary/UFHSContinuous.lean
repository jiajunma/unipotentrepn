import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Continuity with a continuous defining representation. -/
theorem definingMatrixHeight_continuous [TopologicalSpace G] [IsTopologicalGroup G] (R : G →* Matrix I I ℂ) (hR : Continuous R) : Continuous (definingMatrixHeight R) := by
  unfold definingMatrixHeight hsMatrixSquare
  exact (continuous_const.add (hR.norm.pow 2)).add
    ((hR.comp continuous_inv).norm.pow 2)

end BMSZ.Theory.Paper.JAMS
