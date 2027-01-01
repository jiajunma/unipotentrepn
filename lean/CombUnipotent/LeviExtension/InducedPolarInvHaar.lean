import CombUnipotent.LeviExtension.InducedPolarRightHaar
import CombUnipotent.LeviExtension.InducedPolarModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.Positive MeasureTheory MeasureTheory.Measure
open scoped Classical Topology Matrix NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Inversion of a two-sided Haar measure. -/
theorem polar_inv_invariant [T2Space G] [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure] (h : ∀ x : G, modularCharacter x = 1) : μ.IsInvInvariant := by
  letI : μ.IsMulRightInvariant := polar_right_invariant μ h
  exact ClassicalRoots.inversion μ

end BMSZ.Theory.LeviExtension
