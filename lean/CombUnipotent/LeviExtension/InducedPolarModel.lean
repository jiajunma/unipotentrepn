import CombUnipotent.Analysis.NativeGram
import CombUnipotent.Analysis.SphericalRootsOppositeModular
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

noncomputable section

namespace BMSZ.Theory.LeviExtension

open BMSZ.Analysis.Positive MeasureTheory MeasureTheory.Measure
open scoped Classical Topology Matrix NNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The factors inverted by a specified continuous group automorphism. -/
def invertedFactors (θ : G ≃ₜ* G) : Set G := {s | θ s = s⁻¹}

end BMSZ.Theory.LeviExtension
