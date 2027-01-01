import CombUnipotent.Unitary.UFHeightOldWeight
import CombUnipotent.Unitary.UFHeightOne
import CombUnipotent.Unitary.UFHeightModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- The modified test dominates the original one. -/
theorem compactTestNorm_le_subgroup (C : Subgroup G) (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hP : ∀ w : V, ‖P w‖ ≤ ‖w‖) (v : V) : compactTestNorm U P H a v ≤ compactTestNorm U P (subgroupTestHeight C H) a v := by
  unfold compactTestNorm
  refine ciSup_le fun x => ?_
  refine le_trans ?_ (compactTestTerm_le U P (subgroupTestHeight C H) a
    (subgroupTestHeight_one_le C H hH) ha hP v x)
  exact mul_le_mul_of_nonneg_right
    (subgroupTestHeight_old_weight C H a hH ha x) (norm_nonneg _)

end BMSZ.Theory.Paper.JAMS
