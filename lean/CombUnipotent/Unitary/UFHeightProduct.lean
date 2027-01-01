import CombUnipotent.Unitary.UFHeightOne
import CombUnipotent.Unitary.UFHeightOn
import CombUnipotent.Unitary.UFHeightOff
import CombUnipotent.Unitary.UFHeightLeft
import CombUnipotent.Unitary.UFHeightModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical Topology

variable {K G V W Z : Type} [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]

/-- The modified height is submultiplicative. -/
theorem subgroupTestHeight_mul (C : Subgroup G) (H : G → ℝ) (hH : ∀ g, 1 ≤ H g) (hm : ∀ x y, H (x*y) ≤ H x * H y) (hs : ∀ g, H g⁻¹ = H g) (hr : ∀ g k : G, k ∈ C → H (g*k) = H g) (x : G) (y : G) : (subgroupTestHeight C H) (x*y) ≤ (subgroupTestHeight C H) x * (subgroupTestHeight C H) y := by
  classical
  by_cases hxy : x * y ∈ C
  · rw [subgroupTestHeight_on C H (x * y) hxy]
    exact one_le_mul_of_one_le_of_one_le
      (subgroupTestHeight_one_le C H hH x)
      (subgroupTestHeight_one_le C H hH y)
  · rw [subgroupTestHeight_off C H (x * y) hxy]
    by_cases hx : x ∈ C
    · have hy : y ∉ C := by
        intro hy
        exact hxy (C.mul_mem hx hy)
      rw [subgroupTestHeight_off C H y hy,
        subgroupTestHeight_on C H x hx,
        height_left_of_right C H hs hr x y hx, one_mul]
    · by_cases hy : y ∈ C
      · rw [subgroupTestHeight_on C H y hy,
          subgroupTestHeight_off C H x hx, hr x y hy, mul_one]
      · rw [subgroupTestHeight_off C H x hx,
          subgroupTestHeight_off C H y hy]
        exact hm x y

end BMSZ.Theory.Paper.JAMS
