import CombUnipotent.Unitary.UFSelectionModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set Filter
open scoped Classical InnerProductSpace Topology

variable {V J : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The previous seminorm bound absorbs the normalization factor. -/
theorem rayleigh_joint_test (L t τ δ x : ℝ) (hL : 0 ≤ L) (ht : 0 < t) (hx : x ≤ τ) (h : (2 * (1 + t * L)) * τ ≤ δ) : 2 * ((1 + t * L) * x) ≤ δ := by
  have hnonneg : 0 ≤ 2 * (1 + t * L) :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one (mul_nonneg ht.le hL))
  have h' := mul_le_mul_of_nonneg_left hx hnonneg
  rw [mul_assoc] at h'
  exact h'.trans h

end BMSZ.Theory.Paper.JAMS
