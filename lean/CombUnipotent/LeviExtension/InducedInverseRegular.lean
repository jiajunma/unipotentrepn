import CombUnipotent.LeviExtension.InducedInverseDet
import CombUnipotent.LeviExtension.InducedDifferenceModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The actual matrix inverse is a right inverse near zero. -/
theorem factor_inverse_eventual (F : ℝ → Matrix κ κ ℂ) (h0 : F 0 = 1) (hc : ContinuousAt F 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), F t * (F t)⁻¹ = 1 := by
  filter_upwards [(factor_det_limit F h0 hc).eventually_ne one_ne_zero] with t ht
  exact Matrix.mul_nonsing_inv (F t) (isUnit_iff_ne_zero.mpr ht)

end BMSZ.Theory.LeviExtension
