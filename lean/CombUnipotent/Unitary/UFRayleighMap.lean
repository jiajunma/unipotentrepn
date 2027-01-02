import CombUnipotent.Unitary.UFRayleighInverse
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The norm of a linear image grows by at most two on normalization. -/
theorem rayleigh_map (A : V →ₗ[ℝ] V) (u : V) (hu : 1 / 2 ≤ ‖u‖) : ‖A (rayleighUnit u)‖ ≤ 2 * ‖A u‖ := by
  obtain ⟨hpos, hle⟩ := rayleigh_inverse u hu
  change ‖A (‖u‖⁻¹ • u)‖ ≤ 2 * ‖A u‖
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

end BMSZ.Theory.Paper.JAMS
