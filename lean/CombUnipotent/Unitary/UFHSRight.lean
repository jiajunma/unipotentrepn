import CombUnipotent.Unitary.UFHSRightSquare
import CombUnipotent.Unitary.UFHSLeftSquare
import CombUnipotent.Unitary.UFHSUnitary
import CombUnipotent.Unitary.UFHSModel

local notation "mul_inv_rev" => _root_.mul_inv_rev

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The height is right invariant on the compact image. -/
theorem definingMatrixHeight_right (R : G →* Matrix I I ℂ) (i : K →* G) (hK : ∀ k, R (i k) * (R (i k))ᴴ = 1) (g : G) (k : K) : definingMatrixHeight R (g * i k) = definingMatrixHeight R g := by
  unfold definingMatrixHeight
  rw [map_mul R g (i k), mul_inv_rev, ← map_inv i k,
    map_mul R (i k⁻¹) g⁻¹,
    hsMatrixSquare_right (R g) (R (i k)) (hK k),
    hsMatrixSquare_left (R g⁻¹) (R (i k⁻¹))
      (defining_compact_left_inverse R i hK k⁻¹)]

end BMSZ.Theory.Paper.JAMS
