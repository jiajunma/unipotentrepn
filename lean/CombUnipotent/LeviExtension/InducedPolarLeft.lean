import CombUnipotent.LeviExtension.InducedPolarInverted
import CombUnipotent.LeviExtension.InducedPolarCompact
import CombUnipotent.LeviExtension.InducedPolarModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.Positive MeasureTheory MeasureTheory.Measure
open scoped Classical Topology Matrix NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Left compact factorization also gives trivial character. -/
theorem polar_character_left (μ : Measure G) [μ.IsHaarMeasure] (θ : G ≃ₜ* G) (K : Subgroup G) [CompactSpace K] (hp : ∀ x : G, ∃ k : K, ∃ s : G, x = (k : G) * s ∧ s ∈ invertedFactors θ) (x : G) : modularCharacter x = 1 := by
  obtain ⟨k, s, hx, hs⟩ := hp x
  rw [hx, map_mul, polar_compact_factor μ K k, polar_inverted_character μ θ s hs, mul_one]

end BMSZ.Theory.LeviExtension
