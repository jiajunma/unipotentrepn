import CombUnipotent.LeviExtension.InducedInverseCombine
import CombUnipotent.LeviExtension.InducedInverseCriterion
import CombUnipotent.LeviExtension.InducedDifferenceModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The forward matrix difference quotient converges to the tangent. -/
theorem factor_difference_limit (F : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (hF : ∀ a b : κ, HasDerivAt (fun t : ℝ => F t a b) (U a b) 0) : Tendsto (factorDifference F) (𝓝[≠] (0 : ℝ)) (𝓝 U) := by
  apply factor_entry_limit (factorDifference F) U (𝓝[≠] (0 : ℝ))
  intro a b
  exact (factor_derivative_criterion F U a b).mp (hF a b)

end BMSZ.Theory.LeviExtension
