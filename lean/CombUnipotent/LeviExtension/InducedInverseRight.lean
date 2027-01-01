import CombUnipotent.LeviExtension.InducedInverseInverse
import CombUnipotent.LeviExtension.InducedDifferenceModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The second factor tends to one from the local product identity. -/
theorem factor_right_limit (F : ℝ → Matrix κ κ ℂ) (J : ℝ → Matrix κ κ ℂ) (h0 : F 0 = 1) (hc : ContinuousAt F 0) (hi : ∀ᶠ t in 𝓝[≠] (0 : ℝ), F t * J t = 1) : Tendsto J (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  refine (factor_inverse_limit F h0 hc).congr' ?_
  exact hi.mono fun t ht => Matrix.inv_eq_right_inv ht

end BMSZ.Theory.LeviExtension
