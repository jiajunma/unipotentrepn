import CombUnipotent.LeviExtension.InducedDifferenceModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Real difference quotient criterion for a matrix entry. -/
theorem factor_derivative_criterion (F : ℝ → Matrix κ κ ℂ) (U : Matrix κ κ ℂ) (a b : κ) :
    HasDerivAt (fun t : ℝ => F t a b) (U a b) 0 ↔
      Tendsto (fun t => factorDifference F t a b) (𝓝[≠] (0 : ℝ)) (𝓝 (U a b)) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add, factorDifference, Matrix.smul_apply, Matrix.sub_apply]

end BMSZ.Theory.LeviExtension
