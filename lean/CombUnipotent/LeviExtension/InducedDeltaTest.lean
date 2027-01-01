import CombUnipotent.LeviExtension.InducedDeltaTransfer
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

/-- Nonnegative tests for any Haar normalization use the character. -/
theorem levi_character_test [SecondCountableTopology P] (m : Measure P) [m.IsHaarMeasure] (p : P) (f : P → ℝ≥0∞) (hf : Measurable f) : (∫⁻ y, f (y * p) ∂m) = (modularCharacter p : ℝ≥0∞) * ∫⁻ y, f y ∂m := by
  rw [← lintegral_map hf (measurable_mul_const p), levi_character_map m p,
    ← levi_measure_scale, lintegral_smul_measure, smul_eq_mul]

end BMSZ.Theory.LeviExtension
