import CombUnipotent.LeviExtension.InducedCoverConstant
import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- Taking powers removes discontinuity of the chosen section. -/
theorem radical_power_section_at [TopologicalSpace H] [IsTopologicalGroup H] [TopologicalSpace E] (ρ : H →* M) (d : ℕ) (hc : ∀ z, ρ z = 1 → ∀ g, Commute z g) (he : ∀ z, ρ z = 1 → z ^ d = 1) (n : E → M) (s : E → H) (hs : ∀ x, ρ (s x) = n x) (hloc : ∀ a : E, ∃ f : E → H, ContinuousAt f a ∧ ∀ᶠ x in 𝓝 a, ρ (f x) = n x) (a : E) : ContinuousAt (fun y => (s y) ^ d) a := by
  obtain ⟨f, hf, hproj⟩ := hloc a
  apply (hf.pow d).congr
  exact hproj.mono fun x hx =>
    radical_power_constant ρ d hc he (f x) (s x) (hx.trans (hs x).symm)

end BMSZ.Theory.LeviExtension
