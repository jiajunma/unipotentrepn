import CombUnipotent.LeviExtension.InducedHomeModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H E κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- Cancel the lifted radical by multiplication in the source group. -/
theorem levi_home_cancel (ρ : H →* (Matrix κ κ ℂ)) (g y : H) (d : Matrix κ κ ℂ) (hy : ρ g = d * ρ y) : ρ (g * y⁻¹) = d := by
  rw [map_mul, hy, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

end BMSZ.Theory.LeviExtension
