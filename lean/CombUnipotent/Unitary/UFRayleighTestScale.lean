import CombUnipotent.Unitary.UFRayleighInverse
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Normalization increases a nonnegative positively homogeneous test by at most two. -/
theorem rayleigh_test_scale (p : V → ℝ) (hp : ∀ x, 0 ≤ p x) (hS : ∀ (a : ℝ) (x : V), 0 < a → p (a • x) = a * p x) (u : V) (hu : 1 / 2 ≤ ‖u‖) : p (rayleighUnit u) ≤ 2 * p u := by
  obtain ⟨ha, ha2⟩ := rayleigh_inverse u hu
  change p (‖u‖⁻¹ • u) ≤ 2 * p u
  rw [hS _ _ ha]
  exact mul_le_mul_of_nonneg_right ha2 (hp u)

end BMSZ.Theory.Paper.JAMS
