import CombUnipotent.Unitary.UFHeightShift
import CombUnipotent.Unitary.UFHeightModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- The weighted supremum does not increase under the subgroup. -/
theorem compactTestNorm_right_le (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hP : ∀ w : V, ‖P w‖ ≤ ‖w‖) (i : K →* G) (hK : ∀ g k, H (g * i k) = H g) (v : V) (k : K) :
    compactTestNorm U P H a (U (i k) v) ≤ compactTestNorm U P H a v := by
  unfold compactTestNorm
  refine ciSup_le fun g => ?_
  rw [compactTestTerm_right U P H a i hK v k g]
  simpa only [compactTestNorm] using
    (compactTestTerm_le U P H a hH ha hP v (g * i k))

end BMSZ.Theory.Paper.JAMS
