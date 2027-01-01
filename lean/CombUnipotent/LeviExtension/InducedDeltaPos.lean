import CombUnipotent.LeviExtension.InducedDeltaValue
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

/-- The forward scalar is positive even in dimension zero. -/
theorem levi_det_pos (C : N ≃ₗ[ℝ] N) : 0 < leviDetFactor C := by
  rw [← NNReal.coe_pos, levi_det_value]
  exact abs_pos.mpr (LinearEquiv.isUnit_det' C).ne_zero

end BMSZ.Theory.LeviExtension
