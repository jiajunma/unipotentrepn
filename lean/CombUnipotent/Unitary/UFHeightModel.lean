import CombUnipotent.Unitary.UFMeanAction
import CombUnipotent.Unitary.UFTestContribution
import CombUnipotent.Unitary.UFTestNonneg
import CombUnipotent.Unitary.UFTestSmall
import CombUnipotent.Unitary.UFTestAction
import Mathlib.Tactic.Ring

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- Replace the height by one on the specified subgroup for translation estimates. -/
def subgroupTestHeight (C : Subgroup G) (H : G → ℝ) (g : G) : ℝ :=
  if g ∈ C then 1 else H g

end BMSZ.Theory.Paper.JAMS
