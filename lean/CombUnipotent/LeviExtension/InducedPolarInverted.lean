import CombUnipotent.LeviExtension.InducedPolarAutomorphism
import CombUnipotent.LeviExtension.InducedPolarModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.Positive MeasureTheory MeasureTheory.Measure
open scoped Classical Topology Matrix NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The character on a factor inverted by the automorphism. -/
theorem polar_inverted_character (μ : Measure G) [μ.IsHaarMeasure] (θ : G ≃ₜ* G) (s : G) (hs : s ∈ invertedFactors θ) : modularCharacter s = 1 := by
  apply polar_factor_character μ θ s
  change θ s = s⁻¹ at hs
  rw [hs, inv_mul_cancel, map_one]

end BMSZ.Theory.LeviExtension
