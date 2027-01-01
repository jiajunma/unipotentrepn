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

/-- The identity change contributes no factor. -/
theorem levi_det_one (N : Type) [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] : leviDetFactor (LinearEquiv.refl ℝ N) = 1 := by
  have hmap : (LinearEquiv.refl ℝ N).toLinearMap = (LinearMap.id : N →ₗ[ℝ] N) := by
    apply LinearMap.ext
    intro x
    rfl
  simp only [leviDetFactor, hmap, LinearMap.det_id, abs_one, Real.toNNReal_one]

end BMSZ.Theory.LeviExtension
