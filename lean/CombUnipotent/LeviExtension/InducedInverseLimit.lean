import CombUnipotent.LeviExtension.InducedInverseDifference
import CombUnipotent.LeviExtension.InducedInverseRight
import CombUnipotent.LeviExtension.InducedInverseForward
import CombUnipotent.LeviExtension.InducedInverseProduct
import CombUnipotent.LeviExtension.InducedInverseValue
import CombUnipotent.LeviExtension.InducedDifferenceModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The inverse difference quotient tends to minus the forward derivative. -/
theorem factor_inverse_difference_limit (F : ℝ → Matrix κ κ ℂ) (J : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (h0 : F 0 = 1) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => F t a b) (U a b) 0) (hi : ∀ᶠ t in 𝓝[≠] (0 : ℝ), F t * J t = 1) (hj : F 0 * J 0 = 1) : Tendsto (factorDifference J) (𝓝[≠] (0 : ℝ)) (𝓝 (-U)) := by
  have hlim := ((factor_difference_limit F U hF).mul
    (factor_right_limit F J h0 (factor_forward_continuous F U hF) hi)).neg
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hi] with t ht
  exact (factor_inverse_difference F J h0 (factor_inverse_at_zero F J h0 hj) t ht).symm

end BMSZ.Theory.LeviExtension
