import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- The real trace of a sum is the sum of the real traces. -/
theorem frame_trace_sum [Fintype ι] (N : ι → Matrix κ κ ℂ) :
    (Matrix.trace (∑ i : ι, N i)).re = ∑ i : ι, (Matrix.trace (N i)).re := by
  rw [Matrix.trace_sum]
  change Complex.reCLM (∑ i : ι, Matrix.trace (N i)) = ∑ i : ι, Complex.reCLM (Matrix.trace (N i))
  apply map_sum

end BMSZ.Theory.LeviExtension
