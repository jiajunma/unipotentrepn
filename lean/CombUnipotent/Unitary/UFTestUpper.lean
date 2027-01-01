import CombUnipotent.Unitary.UFTestTerm
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- The test is at most the Hilbert norm. -/
theorem compactTestNorm_le (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (v : V) : compactTestNorm U P H a v ≤ ‖v‖ := by
  unfold compactTestNorm
  exact ciSup_le fun g => compactTestTerm_le_norm U P H a hH ha hc v g

end BMSZ.Theory.Paper.JAMS
