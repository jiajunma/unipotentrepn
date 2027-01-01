import CombUnipotent.LeviExtension.InducedPolarSquare
import CombUnipotent.LeviExtension.InducedPolarModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.Positive MeasureTheory MeasureTheory.Measure
open scoped Classical Topology Matrix NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The character on a factor inverted up to a modularly trivial element. -/
theorem polar_factor_character (μ : Measure G) [μ.IsHaarMeasure] (θ : G ≃ₜ* G) (s : G) (h : modularCharacter (θ s * s) = 1) : modularCharacter s = 1 := by
  rw [map_mul, ClassicalRoots.modular_auto μ θ s] at h
  exact polar_nonnegative_square _ h

end BMSZ.Theory.LeviExtension
