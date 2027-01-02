import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Symmetry gives both cross terms in the Rayleigh comparison. -/
theorem rayleigh_expansion (D : V →ₗ[ℝ] V) (hs : ∀ x y, ⟪D x, y⟫_ℝ = ⟪x, D y⟫_ℝ) (t : ℝ) (v : V) : ⟪D (rayleighStep D t v), (rayleighStep D t v)⟫_ℝ = ⟪D v, v⟫_ℝ + 2 * t * ‖D v‖ ^ 2 + t ^ 2 * ⟪D (D v), D v⟫_ℝ := by
  simp only [rayleighStep, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [hs (D v) v, real_inner_self_eq_norm_sq]
  ring

end BMSZ.Theory.Paper.JAMS
