import CombUnipotent.LeviExtension.InducedDeltaTest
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

/-- The intrinsic comparison suffices at any Haar normalization on the parabolic subgroup. -/
theorem levi_intrinsic_iwasawa_modulus [TopologicalSpace J] [IsTopologicalGroup J] [BorelSpace J] [T2Space J] [SecondCountableTopology J] (B : Subgroup J) [LocallyCompactSpace B] (δ : J → ℝ≥0) (he : ∀ p : B, δ p = modularCharacter p) (m : Measure B) [m.IsHaarMeasure] : BMSZ.Analysis.OpenCell.Compact.Iwasawa.Modulus δ m := by
  haveI : SecondCountableTopology B :=
    inferInstanceAs (SecondCountableTopology ↥(B : Set J))
  intro p f hf
  rw [he p]
  exact levi_character_test (P := B) m p f hf

end BMSZ.Theory.LeviExtension
