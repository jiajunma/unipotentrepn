import CombUnipotent.Unitary.UFTestAction
import CombUnipotent.Unitary.UFTestContribution
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The squared Hilbert–Schmidt norm in orthonormal matrix coordinates. -/
def hsMatrixSquare (X : Matrix I I ℂ) : ℝ := ‖X‖ ^ 2

/-- The defining height of (UF1), allowing a matrix quotient of a covering group. -/
def definingMatrixHeight (R : G →* Matrix I I ℂ) (g : G) : ℝ :=
  1 + hsMatrixSquare (R g) + hsMatrixSquare (R g⁻¹)

end BMSZ.Theory.Paper.JAMS
