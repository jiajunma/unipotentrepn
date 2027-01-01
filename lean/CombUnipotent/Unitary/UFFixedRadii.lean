import CombUnipotent.Unitary.UFFixedEstimate
import CombUnipotent.Unitary.UFFixedModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Metric
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Fixed finite images at each radius supply the dyadic premise. -/
theorem compact_image_all_radii (j : W →ₗᵢ[ℝ] V) (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hz : ∀ v, p v = 0 → v = 0) (hc : Continuous p) (hs : ∀ (a : ℝ) (v : V), 0 < a → p (a • v) = a * p v) (L : W → ℝ) (hB : ∀ R : ℝ, 1 ≤ R → compactApproxAt j p L R) : ∀ R : ℝ, 1 ≤ R → ∃ A : ℝ, ∀ w : W, L w ≤ R * ‖w‖ → ‖w‖ ≤ A * (p ∘ j) w := by
  intro R hR
  obtain ⟨A, _, hA⟩ := compact_image_radius_bound j p hp hz hc hs L R (hB R hR)
  exact ⟨A, hA⟩

end BMSZ.Theory.Paper.JAMS
