import CombUnipotent.LeviExtension.InducedCoverFibre
import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- The power is constant on each fibre. -/
theorem radical_power_constant (ρ : H →* M) (d : ℕ) (hc : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ d = 1) (a b : H) (h : ρ a = ρ b) : a ^ d = b ^ d := by
  have hz : ρ (a * b⁻¹) = 1 := radical_power_fibre ρ a b h
  have hpow : ((a * b⁻¹) * b) ^ d = b ^ d := by
    rw [(hc _ hz b).mul_pow d, he _ hz, one_mul]
  simpa [mul_assoc] using hpow

end BMSZ.Theory.LeviExtension
