import CombUnipotent.Unitary.UFOrbitModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace Topology

variable {K V W : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Two opposite variational inequalities imply equality. -/
theorem real_minimum_separates (v w : V) (hv : inner ℝ (0 - v) (w - v) ≤ 0) (hw : inner ℝ (0 - w) (v - w) ≤ 0) : v = w := by
  have hadd :
      inner ℝ (v - w) (v - w) =
        inner ℝ (0 - v) (w - v) + inner ℝ (0 - w) (v - w) := by
    simp only [zero_sub, inner_neg_left, inner_sub_left, inner_sub_right]
    ring
  have hnonpos : inner ℝ (v - w) (v - w) ≤ 0 := by
    rw [hadd]
    exact add_nonpos hv hw
  have hzero : inner ℝ (v - w) (v - w) = 0 :=
    le_antisymm hnonpos real_inner_self_nonneg
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

end BMSZ.Theory.Paper.JAMS
