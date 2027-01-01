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

/-- Reversing the change inverts the factor. -/
theorem levi_det_inv (C : N ≃ₗ[ℝ] N) : leviDetFactor C.symm = (leviDetFactor C)⁻¹ := by
  apply NNReal.coe_injective
  rw [NNReal.coe_inv, levi_det_value, levi_det_value,
    LinearEquiv.det_coe_symm C, abs_inv]

end BMSZ.Theory.LeviExtension
