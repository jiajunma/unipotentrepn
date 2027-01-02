import CombUnipotent.Unitary.UFThresholdBound
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The operator bound is an eventual upper bound at a fixed tolerance. -/
theorem rayleigh_threshold_member (T : ℕ → V →ₗ[ℝ] V) (R : ℕ → V → ℝ → Prop) (N : ℕ) (M : ℝ) (hT : ∀ i, N ≤ i → ∀ v, ‖T i v‖ ≤ M * ‖v‖) : M ∈ rayleighBounds T R := by
  refine ⟨N, 1, one_pos, ?_⟩
  intro i hi v hv _
  exact le_trans (le_abs_self _) (rayleigh_threshold_bound T N M hT i hi v hv)

end BMSZ.Theory.Paper.JAMS
