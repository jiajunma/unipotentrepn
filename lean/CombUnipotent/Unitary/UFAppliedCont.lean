import CombUnipotent.Unitary.UFTestTriangle
import CombUnipotent.Unitary.UFTestUpper
import CombUnipotent.Unitary.UFFixedContinuous
import CombUnipotent.Unitary.UFTestModel
import CombUnipotent.Unitary.UFFixedModel
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {G V W : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Continuity of the actual weighted projection test. -/
theorem compactTestNorm_continuous (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) : Continuous (compactTestNorm U P H a) := by
  refine compact_test_continuous (compactTestNorm U P H a) ?_ ?_
  · intro u v
    exact compactTestNorm_add_le U P H a hH ha hc u v
  · intro v
    exact compactTestNorm_le U P H a hH ha hc v

end BMSZ.Theory.Paper.JAMS
