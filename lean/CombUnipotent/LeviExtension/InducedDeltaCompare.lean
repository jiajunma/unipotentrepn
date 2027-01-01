import CombUnipotent.LeviExtension.InducedDeltaJacobian
import CombUnipotent.LeviExtension.InducedDeltaCharacter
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

/-- The chart Jacobian is the intrinsic modular character. -/
theorem levi_character_of_jacobian (m : Measure P) [m.IsHaarMeasure] (p : P) (C : N ≃ₗ[ℝ] N) (h : m.map (fun y => y * p) = radicalJacobian C • m) : modularCharacter p = leviDetFactor C := by
  exact levi_character_of_map m p (leviDetFactor C) (h.trans (levi_measure_jacobian m C))

end BMSZ.Theory.LeviExtension
