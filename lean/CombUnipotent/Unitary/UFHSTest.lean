import CombUnipotent.Unitary.UFHeightInvariant
import CombUnipotent.Unitary.UFHSLower
import CombUnipotent.Unitary.UFHSRight
import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Right invariance for the defining height and the full unitary action. -/
theorem compactTestNorm_defining_right (R : G →* Matrix I I ℂ) (i : K →* G) (hK : ∀ k, R (i k) * (R (i k))ᴴ = 1) (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (a : ℝ) (ha : 0 ≤ a) (hP : ∀ w : V, ‖P w‖ ≤ ‖w‖) (v : V) (k : K) : compactTestNorm U P (definingMatrixHeight R) a (U (i k) v) = compactTestNorm U P (definingMatrixHeight R) a v := by
  exact compactTestNorm_right_invariant U P (definingMatrixHeight R) a
    (definingMatrixHeight_one_le R) ha hP i (definingMatrixHeight_right R i hK) v k

end BMSZ.Theory.Paper.JAMS
