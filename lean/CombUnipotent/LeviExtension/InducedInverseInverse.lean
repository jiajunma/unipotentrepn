import CombUnipotent.LeviExtension.InducedInverseInverseOne
import CombUnipotent.LeviExtension.InducedDifferenceModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The inverse of the forward curve tends to one at zero. -/
theorem factor_inverse_limit (F : ℝ → Matrix κ κ ℂ) (h0 : F 0 = 1) (hc : ContinuousAt F 0) :
    Tendsto (fun t : ℝ => (F t)⁻¹) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hF : Tendsto F (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa only [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [Function.comp_def, inv_one] using
    (factor_inverse_continuous_one κ).tendsto.comp hF

end BMSZ.Theory.LeviExtension
