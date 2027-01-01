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

/-- The normalized factor squares to the unnormalized determinant. -/
theorem levi_half_square (C : N ≃ₗ[ℝ] N) : leviHalfFactor C * leviHalfFactor C = |LinearMap.det C.toLinearMap| := by
  unfold leviHalfFactor
  rw [Real.mul_self_sqrt (by positivity), levi_det_value]

end BMSZ.Theory.LeviExtension
