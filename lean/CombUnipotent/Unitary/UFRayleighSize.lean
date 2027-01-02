import CombUnipotent.Unitary.UFRayleighPerturb
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The perturbation of a unit stays in a fixed annulus. -/
theorem rayleigh_size (D : V →ₗ[ℝ] V) (C : ℝ) (hD : ∀ x, ‖D x‖ ≤ C * ‖x‖) (t : ℝ) (ht : 0 < t) (htC : t * C ≤ 1 / 2) (v : V) (hv : ‖v‖ = 1) : 1 / 2 ≤ ‖(rayleighStep D t v)‖ ∧ ‖(rayleighStep D t v)‖ ≤ 3 / 2 := by
  have hp : ‖t • D v‖ ≤ (1 / 2 : ℝ) :=
    rayleigh_perturb D C hD t ht htC v hv
  have hadd : ‖v + t • D v‖ ≤ ‖v‖ + ‖t • D v‖ :=
    norm_add_le v (t • D v)
  have hsub : ‖(v + t • D v) - t • D v‖ ≤
      ‖v + t • D v‖ + ‖t • D v‖ :=
    norm_sub_le (v + t • D v) (t • D v)
  have heq : (v + t • D v) - t • D v = v := by
    module
  rw [heq, hv] at hsub
  rw [hv] at hadd
  have hstep : rayleighStep D t v = v + t • D v := rfl
  rw [hstep]
  constructor
  · linarith
  · linarith

end BMSZ.Theory.Paper.JAMS
