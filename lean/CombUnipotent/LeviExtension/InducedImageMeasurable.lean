import CombUnipotent.LeviExtension.InducedImageSubspace
import CombUnipotent.LeviExtension.InducedImageContinuous
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The chart is measurable with the product Borel structure. -/
theorem radical_chart_measurable (X Z : Submodule ℝ (Matrix κ κ ℂ)) [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace (Matrix κ κ ℂ)] [BorelSpace (Matrix κ κ ℂ)] : Measurable (radicalChart X Z) := by
  letI : SecondCountableTopology X := radical_subspace_second_countable X
  letI : SecondCountableTopology Z := radical_subspace_second_countable Z
  exact (radical_chart_continuous X Z).measurable

end BMSZ.Theory.LeviExtension
