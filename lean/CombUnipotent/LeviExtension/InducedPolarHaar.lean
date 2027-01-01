import CombUnipotent.LeviExtension.InducedPolarRight
import CombUnipotent.LeviExtension.InducedPolarRightHaar
import CombUnipotent.LeviExtension.InducedPolarInvHaar
import CombUnipotent.LeviExtension.InducedPolarModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.Positive MeasureTheory MeasureTheory.Measure
open scoped Classical Topology Matrix NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Right and inverse invariance without a unique decomposition. -/
theorem polar_haar_invariance [T2Space G] [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure] (θ : G ≃ₜ* G) (K : Subgroup G) [CompactSpace K] (hp : ∀ x : G, ∃ s : G, ∃ k : K, x = s * (k : G) ∧ s ∈ invertedFactors θ) : μ.IsMulRightInvariant ∧ μ.IsInvInvariant := by
  have hchar : ∀ x : G, modularCharacter x = 1 := polar_character_right μ θ K hp
  exact ⟨polar_right_invariant μ hchar, polar_inv_invariant μ hchar⟩

end BMSZ.Theory.LeviExtension
