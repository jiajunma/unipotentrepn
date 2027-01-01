import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- Every height weight is positive. -/
theorem compactTest_weight_pos (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (g : G) : 0 < H g ^ (-a) := by
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hH g)) (-a)

end BMSZ.Theory.Paper.JAMS
