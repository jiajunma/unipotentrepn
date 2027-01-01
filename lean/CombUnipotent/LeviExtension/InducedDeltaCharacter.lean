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

/-- A finite pushforward identity determines the modular character. -/
theorem levi_character_of_map (m : Measure P) [m.IsHaarMeasure] (p : P) (d : ℝ≥0) (h : m.map (fun y => y * p) = d • m) : modularCharacter p = d := by
  change modularCharacterFun p = d
  simp only [modularCharacterFun_eq_haarScalarFactor m p, h, haarScalarFactor_smul,
    haarScalarFactor_self, smul_eq_mul, mul_one]

end BMSZ.Theory.LeviExtension
