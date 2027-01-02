import CombUnipotent.LeviExtension.InducedHomeModel
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The coordinate readings on the unit diagonal reduce to linear ones. -/
theorem levi_home_unit (l : κ → ℤ) (s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hs : s 1 = 1) (j : ℤ) (p : Matrix κ κ ℂ) (hp : leviBlock l 0 p = 1) : leviBlock l j (leviHalfSkew s (s (leviBlock l 0 p) * p)) = leviBlock l j (leviHalfSkew s p) := by rw [hp, hs, one_mul]

end BMSZ.Theory.LeviExtension
