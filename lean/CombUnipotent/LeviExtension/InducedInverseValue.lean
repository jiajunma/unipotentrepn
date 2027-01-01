import CombUnipotent.LeviExtension.InducedDifferenceModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The inverse factor starts at one. -/
theorem factor_inverse_at_zero (F : ℝ → Matrix κ κ ℂ) (J : ℝ → Matrix κ κ ℂ) (h0 : F 0 = 1) (hj : F 0 * J 0 = 1) : J 0 = 1 := by
  rw [h0, one_mul] at hj
  exact hj

end BMSZ.Theory.LeviExtension
