import CombUnipotent.Unitary.UFHSAdjoint
import CombUnipotent.Unitary.UFHSCancel
import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The compact conjugate transpose is a left inverse. -/
theorem defining_compact_left_inverse (R : G →* Matrix I I ℂ) (i : K →* G) (hK : ∀ k, R (i k) * (R (i k))ᴴ = 1) (k : K) : (R (i k))ᴴ * R (i k) = 1 := by
  rw [defining_compact_adjoint R i hK k, defining_matrix_inverse R (i k)]

end BMSZ.Theory.Paper.JAMS
