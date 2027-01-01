import CombUnipotent.Unitary.UFTestTriangle
import CombUnipotent.Unitary.UFTestUpper
import CombUnipotent.Unitary.UFFixedDistance
import CombUnipotent.Unitary.UFTestModel
import CombUnipotent.Unitary.UFFixedModel
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {G V W : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The weighted test is nonexpanding on the given Hilbert space. -/
theorem compactTestNorm_dist (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ)
    (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (v w : V) :
    dist (compactTestNorm U P H a v) (compactTestNorm U P H a w) ≤ dist v w := by
  exact compact_test_dist_le (compactTestNorm U P H a)
    (fun u w => compactTestNorm_add_le U P H a hH ha hc u w)
    (fun u => compactTestNorm_le U P H a hH ha hc u) v w

end BMSZ.Theory.Paper.JAMS
