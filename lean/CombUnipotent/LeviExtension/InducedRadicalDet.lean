import CombUnipotent.LeviExtension.InducedRadicalModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical ENNReal Topology

variable {X Y L N E P : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
  [Group L] [MeasurableSpace L] [MeasurableMul₂ L]
  [Group P] [MeasurableSpace P] [MeasurableMul₂ P]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N]

/-- The determinant in inverse coordinates is the reciprocal. -/
theorem radical_inverse_determinant (C : N ≃ₗ[ℝ] N) :
    (LinearMap.det C.symm.toLinearMap)⁻¹ = LinearMap.det C.toLinearMap := by
  rw [LinearEquiv.det_coe_symm C, inv_inv]

end BMSZ.Theory.LeviExtension
