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

/-- The finite scalar has the required real value. -/
theorem levi_det_value (C : N ≃ₗ[ℝ] N) : (leviDetFactor C : ℝ) = |LinearMap.det C.toLinearMap| := by
  unfold leviDetFactor
  exact Real.coe_toNNReal _ (abs_nonneg _)

end BMSZ.Theory.LeviExtension
