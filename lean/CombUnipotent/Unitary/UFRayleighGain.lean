import CombUnipotent.Unitary.UFRayleighExpansion
import CombUnipotent.Unitary.UFRayleighRemainder
import CombUnipotent.Unitary.UFRayleighLower
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A symmetric perturbation gains the squared residual times the step. -/
theorem rayleigh_gain (D : V →ₗ[ℝ] V) (C : ℝ) (hD : ∀ x, ‖D x‖ ≤ C * ‖x‖) (hs : ∀ x y, ⟪D x, y⟫_ℝ = ⟪x, D y⟫_ℝ) (t : ℝ) (ht : 0 < t) (htC : t * C ≤ 1 / 2) (v : V) : ⟪D v, v⟫_ℝ + t * ‖D v‖ ^ 2 ≤ ⟪D (rayleighStep D t v), (rayleighStep D t v)⟫_ℝ := by
  rw [rayleigh_expansion D hs t v]
  have h := rayleigh_remainder C t (‖D v‖ ^ 2) ⟪D (D v), D v⟫_ℝ ht htC (sq_nonneg _) (rayleigh_lower D C hD (D v))
  linarith

end BMSZ.Theory.Paper.JAMS
