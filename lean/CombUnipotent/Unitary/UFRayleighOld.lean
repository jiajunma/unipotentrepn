import CombUnipotent.Unitary.UFRayleighMap
import CombUnipotent.Unitary.UFRayleighSize
import CombUnipotent.Unitary.UFRayleighError
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- All old residuals stay controlled after normalization. -/
theorem rayleigh_old (D : V →ₗ[ℝ] V) (C : ℝ) (hD : ∀ x, ‖D x‖ ≤ C * ‖x‖) (t : ℝ) (ht : 0 < t) (htC : t * C ≤ 1 / 2) (v : V) (hv : ‖v‖ = 1) (A : V →ₗ[ℝ] V) (e : ℝ) (he : ‖A (D v) - D (A v)‖ ≤ e) : ‖A (rayleighUnit (rayleighStep D t v))‖ ≤ 2 * ((1 + t * C) * ‖A v‖ + t * e) := by
  have hsize := (rayleigh_size D C hD t ht htC v hv).1
  calc
    ‖A (rayleighUnit (rayleighStep D t v))‖ ≤ 2 * ‖A (rayleighStep D t v)‖ :=
      rayleigh_map A _ hsize
    _ ≤ 2 * ((1 + t * C) * ‖A v‖ + t * e) := by
      exact mul_le_mul_of_nonneg_left (rayleigh_error D C hD A t ht v e he) (by norm_num)

end BMSZ.Theory.Paper.JAMS
