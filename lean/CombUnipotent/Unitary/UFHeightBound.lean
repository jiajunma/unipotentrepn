import CombUnipotent.Unitary.UFHeightNewWeight
import CombUnipotent.Unitary.UFHeightModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- A constant controls the change to the modified height. -/
theorem compactTestNorm_subgroup_le (C : Subgroup G) (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hP : ∀ w : V, ‖P w‖ ≤ ‖w‖) (hr : ∀ g k : G, k ∈ C → H (g*k) = H g) (v : V) : compactTestNorm U P (subgroupTestHeight C H) a v ≤ (H 1) ^ a * compactTestNorm U P H a v := by
  change (⨆ x : G, compactTestTerm U P (subgroupTestHeight C H) a v x) ≤ _
  refine ciSup_le fun x => ?_
  calc
    compactTestTerm U P (subgroupTestHeight C H) a v x
        ≤ ((H 1) ^ a * H x ^ (-a)) * ‖P (U x v)‖ := by
      change (subgroupTestHeight C H x) ^ (-a) * ‖P (U x v)‖ ≤ _
      exact mul_le_mul_of_nonneg_right (subgroupTestHeight_new_weight C H a hH ha hr x) (norm_nonneg _)
    _ = (H 1) ^ a * compactTestTerm U P H a v x := by
      rw [compactTestTerm, mul_assoc]
    _ ≤ (H 1) ^ a * compactTestNorm U P H a v := by
      exact mul_le_mul_of_nonneg_left (compactTestTerm_le U P H a hH ha hP v x)
        (Real.rpow_nonneg (zero_le_one.trans (hH 1)) a)

end BMSZ.Theory.Paper.JAMS
