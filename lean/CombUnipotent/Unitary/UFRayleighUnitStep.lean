import CombUnipotent.Unitary.UFRayleighUnit
import CombUnipotent.Unitary.UFRayleighSize
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The normalized perturbation is a unit. -/
theorem rayleigh_unit_step (D : V →ₗ[ℝ] V) (C : ℝ) (hD : ∀ x, ‖D x‖ ≤ C * ‖x‖) (t : ℝ) (ht : 0 < t) (htC : t * C ≤ 1 / 2) (v : V) (hv : ‖v‖ = 1) : ‖(rayleighUnit (rayleighStep D t v))‖ = 1 := by
  exact (rayleigh_unit (rayleighStep D t v) (rayleigh_size D C hD t ht htC v hv).1).1

end BMSZ.Theory.Paper.JAMS
