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

/-- Composition multiplies the determinant factors. -/
theorem levi_det_comp (C : N ≃ₗ[ℝ] N) (M : N ≃ₗ[ℝ] N) : leviDetFactor (C.trans M) = leviDetFactor C * leviDetFactor M := by
  apply NNReal.coe_injective
  rw [NNReal.coe_mul, levi_det_value, levi_det_value, levi_det_value]
  have h : (C.trans M).toLinearMap = M.toLinearMap.comp C.toLinearMap := by
    ext x
    rfl
  rw [h, LinearMap.det_comp, abs_mul, mul_comm]

end BMSZ.Theory.LeviExtension
