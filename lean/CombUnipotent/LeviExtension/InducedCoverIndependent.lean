import CombUnipotent.LeviExtension.InducedCoverChoice
import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- Two arbitrary sections give exactly the same power lift. -/
theorem radical_power_independent (ρ : H →* M) (d : ℕ) (hc : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ d = 1) (n : E → M) (s : E → H) (hs : ∀ x, ρ (s x) = n x) (q : E → H) (hq : ∀ y, ρ (q y) = n y) : radicalPower s d = radicalPower q d := by
  funext x
  exact radical_power_choice ρ d hc he n s hs x (q ((d : ℝ)⁻¹ • x)) (hq ((d : ℝ)⁻¹ • x))

end BMSZ.Theory.LeviExtension
