import CombUnipotent.Unitary.UFTestShift
import CombUnipotent.Unitary.UFTestContribution
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- The height controls the weighted test under any translation. -/
theorem compactTestNorm_translate (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hm : ∀ g h, H (g*h) ≤ H g * H h) (h : G) (v : V) : compactTestNorm U P H a (U h v) ≤ H h ^ a * compactTestNorm U P H a v := by
  change (⨆ g : G, compactTestTerm U P H a (U h v) g) ≤
    H h ^ a * compactTestNorm U P H a v
  apply ciSup_le
  intro g
  refine le_trans (compactTestTerm_translate U P H a hH ha hm g h v) ?_
  exact mul_le_mul_of_nonneg_left
    (compactTestTerm_le U P H a hH ha hc v (g * h))
    (Real.rpow_nonneg (le_trans (show (0 : ℝ) ≤ 1 from zero_le_one) (hH h)) a)

end BMSZ.Theory.Paper.JAMS
