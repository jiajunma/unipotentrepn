import CombUnipotent.LeviExtension.InducedCoverConstant
import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- The value uses only the image of the chosen root. -/
theorem radical_power_choice (ρ : H →* M) (d : ℕ) (hc : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ d = 1) (n : E → M) (s : E → H) (hs : ∀ x, ρ (s x) = n x) (x : E) (a : H) (ha : ρ a = n ((d : ℝ)⁻¹ • x)) : radicalPower s d x = a ^ d := by
  exact radical_power_constant ρ d hc he (s ((d : ℝ)⁻¹ • x)) a ((hs _).trans ha.symm)

end BMSZ.Theory.LeviExtension
