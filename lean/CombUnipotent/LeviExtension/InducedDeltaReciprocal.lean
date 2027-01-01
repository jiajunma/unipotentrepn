import CombUnipotent.LeviExtension.InducedDeltaInv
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

/-- The half-density factor in inverse coordinates is reciprocal. -/
theorem levi_half_inv (C : N ≃ₗ[ℝ] N) : leviHalfFactor C.symm = (leviHalfFactor C)⁻¹ := by
  unfold leviHalfFactor
  rw [levi_det_inv C, NNReal.coe_inv, Real.sqrt_inv]

end BMSZ.Theory.LeviExtension
