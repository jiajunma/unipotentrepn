import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- The lift at zero is the identity. -/
theorem radical_power_point (ρ : H →* M) (d : ℕ) (he : ∀ z, ρ z = 1 → z ^ d = 1) (n : E → M) (h0 : n 0 = 1) (s : E → H) (hs : ∀ x, ρ (s x) = n x) : radicalPower s d 0 = 1 := by
  unfold radicalPower
  rw [smul_zero]
  apply he
  rw [hs, h0]

end BMSZ.Theory.LeviExtension
