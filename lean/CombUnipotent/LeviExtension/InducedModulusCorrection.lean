import CombUnipotent.LeviExtension.InducedGradeModel
import CombUnipotent.LeviExtension.InducedDeltaModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedCoverCorrection
import CombUnipotent.LeviExtension.InducedImageSubspace

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical Topology NNReal Matrix.Norms.Elementwise

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H]

/-- The fixed skew correction is jointly measurable. -/
theorem levi_modulus_correction (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z) [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] : Measurable (Function.uncurry (radicalCorrection X Z hp)) := by
  letI : SecondCountableTopology X := radical_subspace_second_countable X
  letI : SecondCountableTopology Z := radical_subspace_second_countable Z
  exact (radical_power_correction_continuous X Z hp).measurable

end BMSZ.Theory.LeviExtension
