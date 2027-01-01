import CombUnipotent.LeviExtension.InducedInverseLimit
import CombUnipotent.LeviExtension.InducedInverseEntry
import CombUnipotent.LeviExtension.InducedInverseCriterion
import CombUnipotent.LeviExtension.InducedDifferenceModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- No derivative assumption is needed for the local right inverse. -/
theorem factor_inverse_derivative (F : ℝ → Matrix κ κ ℂ) (J : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (h0 : F 0 = 1) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => F t a b) (U a b) 0) (hi : ∀ᶠ t in 𝓝[≠] (0 : ℝ), F t * J t = 1) (hj : F 0 * J 0 = 1) : ∀ a b : κ, HasDerivAt (fun t : ℝ => J t a b) ((-U) a b) 0 := by
  intro a b
  exact (factor_derivative_criterion J (-U) a b).2
    (factor_limit_entry (factorDifference J) (-U) (𝓝[≠] (0 : ℝ))
      (factor_inverse_difference_limit F J U h0 hF hi hj) a b)

end BMSZ.Theory.LeviExtension
