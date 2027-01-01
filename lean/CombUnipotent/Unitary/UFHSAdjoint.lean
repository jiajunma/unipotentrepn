import CombUnipotent.Unitary.UFHSCancel
import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The compact conjugate transpose is the represented inverse. -/
theorem defining_compact_adjoint (R : G →* Matrix I I ℂ) (i : K →* G) (hK : ∀ k, R (i k) * (R (i k))ᴴ = 1) (k : K) : (R (i k))ᴴ = R (i k)⁻¹ := by
  calc
    (R (i k))ᴴ = 1 * (R (i k))ᴴ := (one_mul _).symm
    _ = (R (i k)⁻¹ * R (i k)) * (R (i k))ᴴ := by rw [defining_matrix_inverse R (i k)]
    _ = R (i k)⁻¹ * (R (i k) * (R (i k))ᴴ) := Matrix.mul_assoc _ _ _
    _ = R (i k)⁻¹ := by rw [hK k, mul_one]

end BMSZ.Theory.Paper.JAMS
