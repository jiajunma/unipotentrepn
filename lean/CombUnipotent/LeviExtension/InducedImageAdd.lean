import CombUnipotent.LeviExtension.InducedImageSubspace
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The sum on a Borel real matrix subspace is measurable. -/
theorem radical_subspace_addition (X : Submodule ℝ (Matrix κ κ ℂ)) [MeasurableSpace X] [BorelSpace X] : MeasurableAdd₂ X := by
  letI : SecondCountableTopology X := radical_subspace_second_countable X
  infer_instance

end BMSZ.Theory.LeviExtension
