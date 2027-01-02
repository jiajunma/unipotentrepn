import CombUnipotent.Unitary.UFRayleighUpper
import CombUnipotent.Unitary.UFRayleighSize
import CombUnipotent.Unitary.UFRayleighGain
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A near maximum controls the original residual without any spectral resolution. -/
theorem rayleigh_step_estimate (D : V →ₗ[ℝ] V) (C : ℝ) (hD : ∀ x, ‖D x‖ ≤ C * ‖x‖) (hs : ∀ x y, ⟪D x, y⟫_ℝ = ⟪x, D y⟫_ℝ) (t : ℝ) (ht : 0 < t) (htC : t * C ≤ 1 / 2) (v : V) (hv : ‖v‖ = 1) (ε : ℝ) (he : 0 ≤ ε) (hlo : -ε ≤ ⟪D v, v⟫_ℝ) (hup : ⟪D (rayleighUnit (rayleighStep D t v)), (rayleighUnit (rayleighStep D t v))⟫_ℝ ≤ ε) : t * ‖D v‖ ^ 2 ≤ 4 * ε := by
  obtain ⟨hsize_lo, hsize_hi⟩ := rayleigh_size D C hD t ht htC v hv
  have hu := rayleigh_upper D (rayleighStep D t v) hsize_lo hsize_hi ε he hup
  have hg := rayleigh_gain D C hD hs t ht htC v
  linarith

end BMSZ.Theory.Paper.JAMS
