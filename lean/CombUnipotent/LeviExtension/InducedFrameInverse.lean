import CombUnipotent.LeviExtension.InducedFrameProduct
import CombUnipotent.LeviExtension.InducedFrameConstant
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix
open scoped Classical Topology ComplexConjugate

variable {κ ι : Type} [Fintype κ]

/-- The derivative forced on the inverse curve. -/
theorem frame_derivative_inverse [DecidableEq κ] (F : ℝ → Matrix κ κ ℂ) (J : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (W : Matrix κ κ ℂ) (h0 : F 0 = 1) (h1 : J 0 = 1) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => F t a b) (U a b) 0) (hJ : ∀ a b : κ, HasDerivAt (fun t : ℝ => J t a b) (W a b) 0) (hi : ∀ t, F t * J t = 1) : W = -U := by
  have hsum : U * J 0 + F 0 * W = (0 : Matrix κ κ ℂ) := by
    ext i j
    have hp := frame_product_derivative F J U W hF hJ i j
    have hc := frame_constant_derivative (1 : Matrix κ κ ℂ) i j
    simp only [hi] at hp
    exact hp.unique hc
  rw [h0, h1, mul_one, one_mul] at hsum
  have h := congrArg (fun M : Matrix κ κ ℂ => -U + M) hsum
  simpa only [← add_assoc, neg_add_cancel, zero_add, add_zero] using h

end BMSZ.Theory.LeviExtension
