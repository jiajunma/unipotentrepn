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

/-- The finite scalar and its extended value act identically on measures. -/
theorem levi_measure_scale (m : Measure P) (d : ℝ≥0) :
    (d : ℝ≥0∞) • m = d • m := by
  apply Measure.ext
  intro s hs
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]

end BMSZ.Theory.LeviExtension
