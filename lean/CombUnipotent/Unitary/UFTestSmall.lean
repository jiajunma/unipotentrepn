import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- The height weights are bounded by one. -/
theorem compactTest_weight_le (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (g : G) : H g ^ (-a) ≤ 1 := by
  rw [Real.rpow_neg (le_trans zero_le_one (hH g))]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow (hH g) ha)

end BMSZ.Theory.Paper.JAMS
