import CombUnipotent.Unitary.UFThresholdLower
import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Attainability bounds the set from below. -/
theorem rayleigh_threshold_bdd (T : ℕ → V →ₗ[ℝ] V) (R : ℕ → V → ℝ → Prop) (N : ℕ) (M : ℝ) (hT : ∀ i, N ≤ i → ∀ v, ‖T i v‖ ≤ M * ‖v‖) (ha : rayleighAttainable R) : BddBelow (rayleighBounds T R) := by
  refine ⟨-M, ?_⟩
  intro b hb
  exact rayleigh_threshold_lower T R N M hT ha b hb

end BMSZ.Theory.Paper.JAMS
