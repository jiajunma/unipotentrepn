import CombUnipotent.Unitary.UFHeightModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- The modified height outside the subgroup. -/
theorem subgroupTestHeight_off (C : Subgroup G) (H : G → ℝ) (x : G) (hx : x ∉ C) : (subgroupTestHeight C H) x = H x := by
  simp [subgroupTestHeight, hx]

end BMSZ.Theory.Paper.JAMS
