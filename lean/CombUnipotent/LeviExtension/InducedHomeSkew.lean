import CombUnipotent.LeviExtension.InducedHomeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The linear reading takes half of the skew difference. -/
theorem levi_home_skew (s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (p : Matrix κ κ ℂ) :
    leviHalfSkew s p = (2 : ℝ)⁻¹ • (p - s p) := by
  rfl

end BMSZ.Theory.LeviExtension
