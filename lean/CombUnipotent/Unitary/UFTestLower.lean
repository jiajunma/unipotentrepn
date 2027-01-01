import CombUnipotent.Unitary.UFTestNonneg
import CombUnipotent.Unitary.UFTestContribution
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- The weighted test is nonnegative. -/
theorem compactTestNorm_nonneg (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (v : V) : 0 ≤ compactTestNorm U P H a v := by
  exact le_trans (compactTestTerm_nonneg U P H a hH v 1)
    (compactTestTerm_le U P H a hH ha hc v 1)

end BMSZ.Theory.Paper.JAMS
