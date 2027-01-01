import CombUnipotent.Analysis.ThetaCompactTypes
import CombUnipotent.Unitary.UFTestInvariant
import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- The entire compact subgroup acts by isometries for the weighted test. -/
theorem compact_test_on_compact (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hP : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hM : ∀ g h, H (g*h) ≤ H g * H h) (hS : ∀ g, H g⁻¹ = H g) (i : K →* G) (hK : ∀ k, H (i k) = 1) (v : V) (k : K) : compactTestNorm U P H a (U (i k) v) ≤ compactTestNorm U P H a v := by
  exact le_of_eq (compactTestNorm_height_one U P H a hH ha hP hM hS (i k) (hK k) v)

end BMSZ.Theory.Paper.JAMS
