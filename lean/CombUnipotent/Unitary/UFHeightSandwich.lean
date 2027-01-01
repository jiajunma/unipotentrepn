import CombUnipotent.Unitary.UFHeightConstant
import CombUnipotent.Unitary.UFHeightOn
import CombUnipotent.Unitary.UFHeightOff
import CombUnipotent.Unitary.UFHeightModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- Comparison of the two heights. -/
theorem subgroupTestHeight_compare (C : Subgroup G) (H : G → ℝ) (hH : ∀ g, 1 ≤ H g) (hr : ∀ g k : G, k ∈ C → H (g*k) = H g) (x : G) :
    (subgroupTestHeight C H) x ≤ H x ∧ H x ≤ H 1 * (subgroupTestHeight C H) x := by
  by_cases hx : x ∈ C
  · rw [subgroupTestHeight_on C H x hx, height_subgroup_constant C H hr x hx]
    exact ⟨hH 1, by rw [mul_one]⟩
  · rw [subgroupTestHeight_off C H x hx]
    refine ⟨le_rfl, ?_⟩
    calc H x = 1 * H x := (one_mul (H x)).symm
      _ ≤ H 1 * H x := mul_le_mul_of_nonneg_right (hH 1) (le_trans zero_le_one (hH x))

end BMSZ.Theory.Paper.JAMS
