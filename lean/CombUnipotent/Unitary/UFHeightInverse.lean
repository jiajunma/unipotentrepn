import CombUnipotent.Unitary.UFHeightModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- Inversion preserves the modified height. -/
theorem subgroupTestHeight_inv (C : Subgroup G) (H : G → ℝ) (hs : ∀ g, H g⁻¹ = H g) (x : G) :
  (subgroupTestHeight C H) x⁻¹ = (subgroupTestHeight C H) x := by
  simp only [subgroupTestHeight, Subgroup.inv_mem_iff, hs]

end BMSZ.Theory.Paper.JAMS
