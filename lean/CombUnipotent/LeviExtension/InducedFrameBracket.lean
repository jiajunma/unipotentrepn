import CombUnipotent.LeviExtension.InducedFrameRight
import CombUnipotent.LeviExtension.InducedFrameProduct
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- Tangent of the two-sided adjoint curve. -/
theorem frame_conjugation_derivative [DecidableEq κ] (F : ℝ → Matrix κ κ ℂ) (J : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (h0 : F 0 = 1) (h1 : J 0 = 1) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => F t a b) (U a b) 0) (hJ : ∀ a b : κ, HasDerivAt (fun t : ℝ => J t a b) ((-U) a b) 0) (M : Matrix κ κ ℂ) (i j : κ) : HasDerivAt (fun t : ℝ => (F t * M * J t) i j) ((U * M - M * U) i j) 0 := by
  simpa only [h0, h1, mul_one, one_mul, mul_neg, sub_eq_add_neg] using
    frame_product_derivative (fun t => F t * M) J (U * M) (-U)
      (frame_right_derivative F U hF M) hJ i j

end BMSZ.Theory.LeviExtension
