import CombUnipotent.Analysis.ThetaCompactTypes
import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- Restriction of a finite-dimensional complex subspace to the reals. -/
theorem compact_type_real (S : Submodule ℂ V) (h : FiniteDimensional ℂ S) : FiniteDimensional ℝ (S.restrictScalars ℝ) := by
  letI := h
  exact FiniteDimensional.trans ℝ ℂ S

end BMSZ.Theory.Paper.JAMS
