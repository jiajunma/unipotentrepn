import CombUnipotent.LeviExtension.InducedGradeModel
import CombUnipotent.LeviExtension.InducedDeltaModel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Subgroup
import CombUnipotent.LeviExtension.InducedCoverLaw
import CombUnipotent.LeviExtension.InducedImageSubspace

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Classical Topology NNReal Matrix.Norms.Elementwise

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace H] [IsTopologicalGroup H]

/-- The skew coordinate product is jointly measurable. -/
theorem levi_modulus_law
    (X Z : Submodule ℝ (Matrix κ κ ℂ))
    (hp : ∀ x y : X, radicalBracket x.val y.val ∈ Z)
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] :
    Measurable (Function.uncurry (fun a b : X × Z => (a.1 + b.1, a.2 + radicalCorrection X Z hp a.1 b.1 + b.2))) := by
  letI : SecondCountableTopology X := radical_subspace_second_countable X
  letI : SecondCountableTopology Z := radical_subspace_second_countable Z
  exact (radical_power_law_continuous X Z hp).measurable

end BMSZ.Theory.LeviExtension
