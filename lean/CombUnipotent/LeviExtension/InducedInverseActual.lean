import CombUnipotent.LeviExtension.InducedInverseForward
import CombUnipotent.LeviExtension.InducedInverseRegular
import CombUnipotent.LeviExtension.InducedInverseDerivative
import CombUnipotent.LeviExtension.InducedDifferenceModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Derivative of the actual projected inverse without a global nonsingularity hypothesis. -/
theorem factor_actual_inverse_derivative (F : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (h0 : F 0 = 1) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => F t a b) (U a b) 0) : ∀ a b : κ, HasDerivAt (fun t : ℝ => (F t)⁻¹ a b) ((-U) a b) 0 := by
  apply factor_inverse_derivative F (fun t => (F t)⁻¹) U h0 hF
  · exact factor_inverse_eventual F h0 (factor_forward_continuous F U hF)
  · rw [h0, inv_one, one_mul]

end BMSZ.Theory.LeviExtension
