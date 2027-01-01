import CombUnipotent.Unitary.UFTestContribution
import CombUnipotent.Unitary.UFTestPositive
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- The test satisfies the triangle inequality. -/
theorem compactTestNorm_add_le (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hc : ∀ w : V, ‖P w‖ ≤ ‖w‖) (v w : V) : compactTestNorm U P H a (v+w) ≤ compactTestNorm U P H a v + compactTestNorm U P H a w := by
  refine ciSup_le fun g => ?_
  have hweight : 0 ≤ H g ^ (-a) := (compactTest_weight_pos H a hH g).le
  calc
    compactTestTerm U P H a (v + w) g
        ≤ H g ^ (-a) * (‖P (U g v)‖ + ‖P (U g w)‖) := by
          unfold compactTestTerm
          refine mul_le_mul_of_nonneg_left ?_ hweight
          simpa only [map_add] using norm_add_le (P (U g v)) (P (U g w))
    _ = compactTestTerm U P H a v g + compactTestTerm U P H a w g := by
          simp only [compactTestTerm, mul_add]
    _ ≤ compactTestNorm U P H a v + compactTestNorm U P H a w :=
          add_le_add (compactTestTerm_le U P H a hH ha hc v g)
            (compactTestTerm_le U P H a hH ha hc w g)

end BMSZ.Theory.Paper.JAMS
