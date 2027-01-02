import CombUnipotent.LeviExtension.InducedCoverAt
import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- Local continuous sections give a continuous power lift. -/
theorem radical_power_continuous [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E] [ContinuousSMul ℝ E] (ρ : H →* M) (d : ℕ) (hc : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ d = 1) (n : E → M) (s : E → H) (hs : ∀ x, ρ (s x) = n x) (hloc : ∀ a : E, ∃ f : E → H, ContinuousAt f a ∧ ∀ᶠ x in 𝓝 a, ρ (f x) = n x) : Continuous (radicalPower s d) := by
  have h : Continuous (fun y => (s y) ^ d) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    exact radical_power_section_at ρ d hc he n s hs hloc a
  exact h.comp (continuous_id.const_smul ((d : ℝ)⁻¹))

end BMSZ.Theory.LeviExtension
