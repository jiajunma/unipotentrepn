import CombUnipotent.LeviExtension.InducedRadicalDet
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

/-- An inverse real linear change contributes the forward absolute determinant. -/
theorem radical_inverse_measure (ν : Measure N) [ν.IsAddHaarMeasure] (C : N ≃ₗ[ℝ] N) : ν.map C.symm = radicalJacobian C • ν := by
  change ν.map C.symm.toLinearMap = radicalJacobian C • ν
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar ν
    (f := C.symm.toLinearMap) C.symm.isUnit_det'.ne_zero]
  simp only [radical_inverse_determinant C, radicalJacobian]

end BMSZ.Theory.LeviExtension
