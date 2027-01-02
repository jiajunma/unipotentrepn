import CombUnipotent.Unitary.UFThresholdBound
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The opposite operator bound is a lower bound on the entire set. -/
theorem rayleigh_threshold_lower (T : ℕ → V →ₗ[ℝ] V) (R : ℕ → V → ℝ → Prop) (N : ℕ) (M : ℝ) (hT : ∀ i, N ≤ i → ∀ v, ‖T i v‖ ≤ M * ‖v‖) (ha : rayleighAttainable R) (b : ℝ) (hb : b ∈ rayleighBounds T R) : -M ≤ b := by
  rcases hb with ⟨m, δ, hδ, hbnd⟩
  rcases ha (max N m) δ hδ with ⟨i, v, hi, hv, hR⟩
  exact (neg_le_of_abs_le (rayleigh_threshold_bound T N M hT i ((le_max_left N m).trans hi) v hv)).trans
    (hbnd i ((le_max_right N m).trans hi) v hv hR)

end BMSZ.Theory.Paper.JAMS
