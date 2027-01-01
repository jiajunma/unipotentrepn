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

/-- The character controls right translation for every normalization. -/
theorem levi_character_map [SecondCountableTopology P] (m : Measure P) [m.IsHaarMeasure] (p : P)  : m.map (fun y => y * p) = modularCharacter p • m := by
  rw [isMulLeftInvariant_eq_smul (m.map (· * p)) m,
    ← modularCharacterFun_eq_haarScalarFactor m]
  rfl

end BMSZ.Theory.LeviExtension
