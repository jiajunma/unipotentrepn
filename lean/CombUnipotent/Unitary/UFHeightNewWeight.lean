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

/-- A uniform bound for the modified weight. -/
theorem subgroupTestHeight_new_weight (C : Subgroup G) (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hr : ∀ g k : G, k ∈ C → H (g*k) = H g) (x : G) : ((subgroupTestHeight C H) x) ^ (-a) ≤ (H 1) ^ a * H x ^ (-a) := by
  by_cases hx : x ∈ C
  · have hH1 : 0 < H 1 := zero_lt_one.trans_le (hH 1)
    have hpow : 0 < H 1 ^ a := Real.rpow_pos_of_pos hH1 a
    apply le_of_eq
    rw [subgroupTestHeight_on C H x hx, Real.one_rpow,
      height_subgroup_constant C H hr x hx,
      Real.rpow_neg (zero_le_one.trans (hH 1)) a,
      mul_inv_cancel₀ (ne_of_gt hpow)]
  · rw [subgroupTestHeight_off C H x hx]
    calc
      H x ^ (-a) = 1 * H x ^ (-a) := (one_mul _).symm
      _ ≤ H 1 ^ a * H x ^ (-a) :=
        mul_le_mul_of_nonneg_right (Real.one_le_rpow (hH 1) ha)
          (Real.rpow_nonneg (zero_le_one.trans (hH x)) (-a))

end BMSZ.Theory.Paper.JAMS
