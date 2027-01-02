import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- Equal images give a quotient in the identity fibre. -/
theorem radical_power_fibre (ρ : H →* M) (a b : H) (h : ρ a = ρ b) : ρ (a * b⁻¹) = 1 := by
  rw [map_mul, h, ← map_mul, mul_inv_cancel, map_one]

end BMSZ.Theory.LeviExtension
