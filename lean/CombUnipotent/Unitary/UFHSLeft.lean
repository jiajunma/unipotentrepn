import CombUnipotent.Unitary.UFHSInverse
import CombUnipotent.Unitary.UFHSRight
import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The height is left invariant on the compact image. -/
theorem definingMatrixHeight_left (R : G →* Matrix I I ℂ) (i : K →* G) (hK : ∀ k, R (i k) * (R (i k))ᴴ = 1) (g : G) (k : K) : definingMatrixHeight R (i k * g) = definingMatrixHeight R g := by
  rw [← definingMatrixHeight_inv R (i k * g), _root_.mul_inv_rev,
    ← map_inv i k, definingMatrixHeight_right R i hK g⁻¹ k⁻¹]
  exact definingMatrixHeight_inv R g

end BMSZ.Theory.Paper.JAMS
