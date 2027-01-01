import CombUnipotent.LeviExtension.InducedPolarRightMeasure
import CombUnipotent.LeviExtension.InducedPolarModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.Positive MeasureTheory MeasureTheory.Measure
open scoped Classical Topology Matrix NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Right invariant Haar measure from the modular character. -/
theorem polar_right_invariant [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure]
    (h : ∀ x : G, modularCharacter x = 1) : μ.IsMulRightInvariant := by
  constructor
  intro x
  exact polar_map_mul_right μ h x

end BMSZ.Theory.LeviExtension
