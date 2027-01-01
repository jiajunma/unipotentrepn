import CombUnipotent.LeviExtension.InducedFrameProduct
import CombUnipotent.LeviExtension.InducedFrameConstant
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- Multiplication on the right by a fixed matrix. -/
theorem frame_right_derivative (F : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => F t a b) (U a b) 0) (M : Matrix κ κ ℂ) (i j : κ) : HasDerivAt (fun t : ℝ => (F t * M) i j) ((U * M) i j) 0 := by
  simpa using
    frame_product_derivative F (fun _ => M) U (0 : Matrix κ κ ℂ) hF
      (fun a b => frame_constant_derivative M a b) i j

end BMSZ.Theory.LeviExtension
