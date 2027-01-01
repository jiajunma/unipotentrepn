import CombUnipotent.LeviExtension.InducedPolarModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.Positive MeasureTheory MeasureTheory.Measure
open scoped Classical Topology Matrix NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The ambient character on a compact subgroup. -/
theorem polar_compact_factor (μ : Measure G) [μ.IsHaarMeasure] (K : Subgroup G) [CompactSpace K] (k : K) :
    modularCharacter (k : G) = 1 := by
  exact CartanIwasawa.compact_character μ k

end BMSZ.Theory.LeviExtension
