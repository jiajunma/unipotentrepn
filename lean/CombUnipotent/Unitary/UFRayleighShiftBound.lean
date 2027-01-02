import CombUnipotent.Unitary.UFRayleighShift
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The scalar shift increases a norm bound by at most its absolute value. -/
theorem rayleigh_shift_bound (T : V →ₗ[ℝ] V) (β : ℝ) (M : ℝ) (hM : ∀ x, ‖T x‖ ≤ M * ‖x‖) (v : V) : ‖(rayleighShift T β) v‖ ≤ (M + |β|) * ‖v‖ := by
  rw [rayleigh_shift T β v]
  have hβ : ‖β • v‖ = |β| * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  have hsub := norm_sub_le (T v) (β • v)
  rw [hβ] at hsub
  have hTv := hM v
  rw [add_mul]
  linarith

end BMSZ.Theory.Paper.JAMS
