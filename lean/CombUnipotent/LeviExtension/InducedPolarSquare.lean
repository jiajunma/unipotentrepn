import CombUnipotent.LeviExtension.InducedPolarModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.Positive MeasureTheory MeasureTheory.Measure
open scoped Classical Topology Matrix NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A nonnegative scalar with square one. -/
theorem polar_nonnegative_square (b : ℝ≥0) (h : b * b = 1) : b = 1 := by
  apply (sq_eq_sq₀ (show 0 ≤ b from bot_le) zero_le_one).mp
  rw [pow_two, h, one_pow]

end BMSZ.Theory.LeviExtension
