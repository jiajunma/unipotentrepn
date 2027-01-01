import CombUnipotent.LeviExtension.InducedFrameProduct
import CombUnipotent.LeviExtension.InducedFrameConstant
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- Multiplication on the left by a fixed matrix. -/
theorem frame_left_derivative (F : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => F t a b) (U a b) 0) (M : Matrix κ κ ℂ) (i j : κ) : HasDerivAt (fun t : ℝ => (M * F t) i j) ((M * U) i j) 0 := by
  simpa only [zero_mul, zero_add] using
    frame_product_derivative (fun _ => M) F 0 U (frame_constant_derivative M) hF i j

end BMSZ.Theory.LeviExtension
