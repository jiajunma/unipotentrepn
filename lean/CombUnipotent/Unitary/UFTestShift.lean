import CombUnipotent.Unitary.UFTestAction
import CombUnipotent.Unitary.UFTestHeight
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- Bound the test term at a translate. -/
theorem compactTestTerm_translate
    (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ)
    (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hm : ∀ g h, H (g*h) ≤ H g * H h)
    (g h : G) (v : V) :
    compactTestTerm U P H a (U h v) g ≤ H h ^ a * compactTestTerm U P H a v (g*h) := by
  unfold compactTestTerm
  rw [← compactTest_mul_apply U g h v]
  calc
    H g ^ (-a) * ‖P (U (g * h) v)‖
        ≤ (H h ^ a * H (g * h) ^ (-a)) * ‖P (U (g * h) v)‖ :=
      mul_le_mul_of_nonneg_right (compactTest_weight_translate H a hH ha hm g h)
        (norm_nonneg _)
    _ = H h ^ a * (H (g * h) ^ (-a) * ‖P (U (g * h) v)‖) := by
      ring

end BMSZ.Theory.Paper.JAMS
