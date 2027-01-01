import CombUnipotent.Unitary.UFHeightModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- The original height is constant on the subgroup. -/
theorem height_subgroup_constant (C : Subgroup G) (H : G → ℝ) (hr : ∀ g k : G, k ∈ C → H (g*k) = H g) (x : G) (hx : x ∈ C) : H x = H 1 := by
  simpa using hr 1 x hx

end BMSZ.Theory.Paper.JAMS
