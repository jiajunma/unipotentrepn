import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The expectations of unit vectors lie in the same bounded interval on the given tail. -/
theorem rayleigh_threshold_bound (T : ℕ → V →ₗ[ℝ] V) (N : ℕ) (M : ℝ) (hT : ∀ i, N ≤ i → ∀ v, ‖T i v‖ ≤ M * ‖v‖) (i : ℕ) (hi : N ≤ i) (v : V) (hv : ‖v‖ = 1) : |⟪T i v, v⟫_ℝ| ≤ M := by
  have h := abs_real_inner_le_norm (T i v) v
  have hT' := hT i hi v
  rw [hv, mul_one] at h hT'
  exact le_trans h hT'

end BMSZ.Theory.Paper.JAMS
