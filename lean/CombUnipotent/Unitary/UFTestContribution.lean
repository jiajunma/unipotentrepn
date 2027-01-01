import CombUnipotent.Unitary.UFTestBounded
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- Each translate is controlled by the supremum. -/
theorem compactTestTerm_le (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (v : V) (g : G) : compactTestTerm U P H a v g ≤ compactTestNorm U P H a v := by
  rw [compactTestNorm]
  exact le_ciSup (compactTestTerm_bddAbove U P H a hH ha hc v) g

end BMSZ.Theory.Paper.JAMS
