import CombUnipotent.Unitary.UFTestPositive
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- The individual tests are nonnegative. -/
theorem compactTestTerm_nonneg (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ)
    (hH : ∀ g, 1 ≤ H g) (v : V) (g : G) : 0 ≤ compactTestTerm U P H a v g := by
  rw [compactTestTerm]
  exact mul_nonneg (compactTest_weight_pos H a hH g).le (norm_nonneg _)

end BMSZ.Theory.Paper.JAMS
