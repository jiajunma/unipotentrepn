import CombUnipotent.LeviExtension.InducedImageCountable
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Every real subspace with the induced matrix topology is second countable. -/
theorem radical_subspace_second_countable (X : Submodule ℝ (Matrix κ κ ℂ)) : SecondCountableTopology X := by
  letI : SecondCountableTopology (Matrix κ κ ℂ) := radical_matrix_second_countable κ
  exact inferInstanceAs (SecondCountableTopology ↥(X : Set (Matrix κ κ ℂ)))

end BMSZ.Theory.LeviExtension
