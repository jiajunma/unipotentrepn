import CombUnipotent.Unitary.UFFixedEstimate
import CombUnipotent.Unitary.UFFixedModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Metric
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Vanishing of all derivatives gives a uniform coefficient at every radius. -/
theorem compact_image_zero_derivatives (j : W →ₗᵢ[ℝ] V) (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hz : ∀ v, p v = 0 → v = 0) (hc : Continuous p) (hs : ∀ (a : ℝ) (v : V), 0 < a → p (a • v) = a * p v) (L : W → ℝ) (h0 : ∀ w, L w = 0) (h : compactApproxAt j p L 1) : ∃ A : ℝ, 0 < A ∧ ∀ w : W, ‖w‖ ≤ A * p (j w) := by
  obtain ⟨A, hA, hbound⟩ := compact_image_radius_bound j p hp hz hc hs L 1 h
  refine ⟨A, hA, fun w => ?_⟩
  apply hbound w
  rw [h0 w]
  positivity

end BMSZ.Theory.Paper.JAMS
