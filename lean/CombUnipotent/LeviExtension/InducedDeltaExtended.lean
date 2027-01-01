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

/-- The same scalar in the extended nonnegative reals is the chart factor. -/
theorem levi_det_extended (C : N ≃ₗ[ℝ] N) :
    (leviDetFactor C : ℝ≥0∞) = radicalJacobian C := by
  unfold leviDetFactor radicalJacobian
  rfl

end BMSZ.Theory.LeviExtension
