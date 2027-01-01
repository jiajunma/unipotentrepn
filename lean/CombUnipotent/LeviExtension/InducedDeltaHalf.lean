import CombUnipotent.LeviExtension.InducedDeltaPos
import CombUnipotent.LeviExtension.InducedDeltaModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical ENNReal NNReal Topology

variable {J L N P : Type} [Group J] [MeasurableSpace J]
  [Group L] [MeasurableSpace L] [MeasurableMul₂ L]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [LocallyCompactSpace P] [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N]

/-- The normalization uses a positive real scalar. -/
theorem levi_half_pos (C : N ≃ₗ[ℝ] N) : 0 < leviHalfFactor C := by
  apply Real.sqrt_pos.2
  exact_mod_cast levi_det_pos C

end BMSZ.Theory.LeviExtension
