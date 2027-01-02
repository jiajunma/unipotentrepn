import CombUnipotent.Unitary.UFSelectionModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A single positive coefficient allows a positive tolerance. -/
theorem rayleigh_joint_ratio (A : ℝ) (hA : 0 < A) (δ : ℝ) (hδ : 0 < δ) : 0 < δ / A ∧ A * (δ / A) ≤ δ := by
  refine ⟨div_pos hδ hA, ?_⟩
  rw [mul_comm A (δ / A), div_mul_cancel₀ δ hA.ne']

end BMSZ.Theory.Paper.JAMS
