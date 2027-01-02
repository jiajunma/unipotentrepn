import CombUnipotent.LeviExtension.InducedGradeModel
import CombUnipotent.LeviExtension.InducedDeltaModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedImageAdd

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical Topology NNReal Matrix.Norms.Elementwise

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H]

/-- The product on the two skew subspaces is additive Haar. -/
theorem levi_modulus_additive_haar (X Z : Submodule ℝ (Matrix κ κ ℂ)) [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure X) [SFinite ν] [ν.IsAddHaarMeasure] (ξ : Measure Z) [SFinite ξ] [ξ.IsAddHaarMeasure] : (ν.prod ξ).IsAddHaarMeasure := by
  letI : MeasurableAdd₂ X := radical_subspace_addition X
  letI : MeasurableAdd₂ Z := radical_subspace_addition Z
  infer_instance

end BMSZ.Theory.LeviExtension
