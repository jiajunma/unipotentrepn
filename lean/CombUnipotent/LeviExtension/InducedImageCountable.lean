import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Finite complex matrices have a second countable topology. -/
theorem radical_matrix_second_countable (ι : Type) [Fintype ι] : SecondCountableTopology (Matrix ι ι ℂ) := by
  change SecondCountableTopology (ι → ι → ℂ)
  infer_instance

end BMSZ.Theory.LeviExtension
