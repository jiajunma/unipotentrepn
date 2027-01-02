import CombUnipotent.LeviExtension.InducedGradeModel
import CombUnipotent.LeviExtension.InducedDeltaModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedImageAdd
import CombUnipotent.LeviExtension.InducedRadicalBoth
import CombUnipotent.LeviExtension.InducedRadicalBase
import CombUnipotent.LeviExtension.InducedModulusCorrection

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical Topology NNReal Matrix.Norms.Elementwise

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H]

/-- Both skew translations preserve the additive product measure. -/
theorem levi_modulus_layer (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] (ν : Measure X) [SFinite ν] [ν.IsAddHaarMeasure] (ξ : Measure Z) [SFinite ξ] [ξ.IsAddHaarMeasure] (a : X × Z) : MeasurePreserving ((fun a b : X × Z => (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2)) a) (ν.prod ξ) (ν.prod ξ) ∧ MeasurePreserving (fun x => (fun a b : X × Z => (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2)) x a) (ν.prod ξ) (ν.prod ξ) := by
  letI : MeasurableAdd₂ X := radical_subspace_addition X
  letI : MeasurableAdd₂ Z := radical_subspace_addition Z
  have h := radical_layer_translations ν ξ (fun x y : X => x + y)
    (radicalCorrection X Z hp)
    (fun x => (radical_additive_base ν x).1)
    (fun x => (radical_additive_base ν x).2)
    (levi_modulus_correction X Z hp) a
  exact h

end BMSZ.Theory.LeviExtension
