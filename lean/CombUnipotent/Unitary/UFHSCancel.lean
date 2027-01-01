import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The inverse group element gives a matrix left inverse. -/
theorem defining_matrix_inverse (R : G →* Matrix I I ℂ) (g : G) :
    R g⁻¹ * R g = 1 := by
  rw [← map_mul, inv_mul_cancel, map_one]

end BMSZ.Theory.Paper.JAMS
