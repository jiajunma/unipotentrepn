import CombUnipotent.Unitary.UFHeightOn
import CombUnipotent.Unitary.UFHeightOff
import CombUnipotent.Unitary.UFHeightModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- The new weight dominates the original. -/
theorem subgroupTestHeight_old_weight (C : Subgroup G) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (x : G) : H x ^ (-a) ≤ ((subgroupTestHeight C H) x) ^ (-a) := by
  by_cases hx : x ∈ C
  · rw [subgroupTestHeight_on C H x hx, Real.one_rpow]
    exact compactTest_weight_le H a hH ha x
  · rw [subgroupTestHeight_off C H x hx]

end BMSZ.Theory.Paper.JAMS
