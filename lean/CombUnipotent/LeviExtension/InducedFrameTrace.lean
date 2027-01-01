import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- Entry derivatives determine the derivative of the complex trace. -/
theorem frame_trace_derivative (F : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => F t a b) (U a b) 0) : HasDerivAt (fun t : ℝ => Matrix.trace (F t)) (Matrix.trace U) 0 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  apply HasDerivAt.fun_sum
  intro i hi
  exact hF i i

end BMSZ.Theory.LeviExtension
