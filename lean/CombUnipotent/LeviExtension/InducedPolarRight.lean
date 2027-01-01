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

/-- Right compact factorization gives trivial character. -/
theorem polar_character_right (μ : Measure G) [μ.IsHaarMeasure] (θ : G ≃ₜ* G) (K : Subgroup G) [CompactSpace K] (hp : ∀ x : G, ∃ s : G, ∃ k : K, x = s * (k : G) ∧ s ∈ invertedFactors θ) (x : G) : modularCharacter x = 1 := by
  obtain ⟨s, k, hx, hs⟩ := hp x
  rw [hx, map_mul, polar_inverted_character μ θ s hs,
    polar_compact_factor μ K k, mul_one]

end BMSZ.Theory.LeviExtension
