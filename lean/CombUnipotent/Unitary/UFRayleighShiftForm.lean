import CombUnipotent.Unitary.UFRayleighShift
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Centering a symmetric operator preserves symmetry. -/
theorem rayleigh_shift_form (T : V →ₗ[ℝ] V) (β : ℝ) (hs : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (x y : V) : ⟪(rayleighShift T β) x, y⟫_ℝ = ⟪x, (rayleighShift T β) y⟫_ℝ := by
  simp only [rayleigh_shift, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hs x y] <;> ring

end BMSZ.Theory.Paper.JAMS
