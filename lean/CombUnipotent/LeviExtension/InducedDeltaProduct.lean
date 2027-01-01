import CombUnipotent.LeviExtension.InducedDeltaMul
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

/-- The positive half-density factor multiplies under composition. -/
theorem levi_half_comp (C : N ≃ₗ[ℝ] N) (M : N ≃ₗ[ℝ] N) : leviHalfFactor (C.trans M) = leviHalfFactor C * leviHalfFactor M := by
  unfold leviHalfFactor
  rw [levi_det_comp, NNReal.coe_mul]
  exact Real.sqrt_mul (by positivity) _

end BMSZ.Theory.LeviExtension
