import CombUnipotent.LeviExtension.InducedJTwoFactor
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The section identity holds along the punctured parameter. -/
theorem invertedValue_factor_eventually (S : Sections D X Y) (k : K) (y : Y.V) (g : ℝ → G) (p : ℝ → Q) (c : ℝ → K) (he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (k : G)⁻¹ * g t = (p t : G) * (c t : G) * (k : G)⁻¹) : ∀ᶠ t in 𝓝[≠] (0 : ℝ), invertedValue S k (Y.act (g t) y) = normalizedOperator S (p t) (invertedValue S (k * (c t)⁻¹) y) := by
  filter_upwards [he] with t ht
  exact invertedValue_factor S k y (g t) (p t) (c t) ht

end BMSZ.Theory.LeviExtension
