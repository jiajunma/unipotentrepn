import CombUnipotent.Unitary.UFRayleighShift
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- On units centering subtracts the candidate expectation. -/
theorem rayleigh_shift_unit (T : V →ₗ[ℝ] V) (β : ℝ) (v : V) (hv : ‖v‖ = 1) : ⟪(rayleighShift T β) v, v⟫_ℝ = ⟪T v, v⟫_ℝ - β := by
  rw [rayleigh_shift, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
  ring

end BMSZ.Theory.Paper.JAMS
