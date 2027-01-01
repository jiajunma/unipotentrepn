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

/-- Lower bound everywhere. -/
theorem subgroupTestHeight_one_le (C : Subgroup G) (H : G → ℝ) (hH : ∀ g, 1 ≤ H g) (x : G) : 1 ≤ (subgroupTestHeight C H) x := by
  by_cases hx : x ∈ C
  · rw [subgroupTestHeight_on C H x hx]
  · rw [subgroupTestHeight_off C H x hx]
    exact hH x

end BMSZ.Theory.Paper.JAMS
