import CombUnipotent.Unitary.UFFixedLower
import CombUnipotent.Unitary.UFFixedScale
import CombUnipotent.Unitary.UFFixedModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Metric
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- On every finite-dimensional subspace the test dominates the ambient norm up to a constant. -/
theorem compact_test_finite_bound (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hz : ∀ v, p v = 0 → v = 0) (hc : Continuous p) (hs : ∀ (a : ℝ) (v : V), 0 < a → p (a • v) = a * p v) (E : Submodule ℝ V) [FiniteDimensional ℝ E] : ∃ A : ℝ, 0 < A ∧ ∀ v ∈ E, ‖v‖ ≤ A * p v := by
  obtain ⟨μ, hμ, hl⟩ := compact_test_sphere_lower p hp hz hc E
  refine ⟨μ⁻¹, inv_pos.mpr hμ, ?_⟩
  intro v hv
  by_cases hx : 0 < ‖(⟨v, hv⟩ : E)‖
  · have hscale := compact_test_scale p hs E μ hl (⟨v, hv⟩ : E) hx
    have hμ0 : μ ≠ 0 := ne_of_gt hμ
    calc
      ‖v‖ = μ⁻¹ * (μ * ‖v‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hμ0, one_mul]
      _ ≤ μ⁻¹ * p v := mul_le_mul_of_nonneg_left hscale (inv_nonneg.mpr hμ.le)
  · have hnorm0 : ‖v‖ = 0 := by
      have h1 : ‖(⟨v, hv⟩ : E)‖ = 0 := le_antisymm (le_of_not_gt hx) (norm_nonneg _)
      exact h1
    rw [hnorm0]
    exact mul_nonneg (inv_nonneg.mpr hμ.le) (hp v)

end BMSZ.Theory.Paper.JAMS
