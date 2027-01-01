import CombUnipotent.LeviExtension.InducedDeltaExtended
import CombUnipotent.LeviExtension.InducedDeltaScale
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

/-- The radical Jacobian on measures is the finite determinant factor. -/
theorem levi_measure_jacobian (m : Measure P) (C : N ≃ₗ[ℝ] N) :
    radicalJacobian C • m = leviDetFactor C • m := by
  rw [← levi_det_extended C, levi_measure_scale]

end BMSZ.Theory.LeviExtension
