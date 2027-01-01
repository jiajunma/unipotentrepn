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

/-- On the parabolic subgroup an intrinsic prescription is a positive character. -/
theorem levi_delta_restriction [TopologicalSpace J] [IsTopologicalGroup J] [BorelSpace J] [T2Space J] [SecondCountableTopology J] (B : Subgroup J) [LocallyCompactSpace B] (δ : J → ℝ≥0) (he : ∀ p : B, δ p = modularCharacter p) (p r : B) : 0 < δ p ∧ δ (p * r : B) = δ p * δ r ∧ δ (p⁻¹ : B) * δ p = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [he p]
    exact modularCharacterFun_pos p
  · rw [he (p * r), he p, he r]
    exact map_mul modularCharacter p r
  · rw [he p⁻¹, he p]
    rw [← map_mul, inv_mul_cancel, map_one]

end BMSZ.Theory.LeviExtension
