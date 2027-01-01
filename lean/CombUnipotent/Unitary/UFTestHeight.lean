import CombUnipotent.Unitary.UFTestModel

local notation "div_le_div_iff" => div_le_div_iff₀

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- Submultiplicativity gives the translated weight estimate. -/
theorem compactTest_weight_translate (H : G → ℝ) (a : ℝ) (hH : ∀ g, 1 ≤ H g) (ha : 0 ≤ a) (hm : ∀ g h, H (g*h) ≤ H g * H h) (g h : G) : H g ^ (-a) ≤ H h ^ a * H (g*h) ^ (-a) := by
  have hHg : 0 < H g := lt_of_lt_of_le one_pos (hH g)
  have hHh : 0 < H h := lt_of_lt_of_le one_pos (hH h)
  have hHgh : 0 < H (g * h) := lt_of_lt_of_le one_pos (hH (g * h))
  have hX : 0 < H g ^ a := Real.rpow_pos_of_pos hHg a
  have hZ : 0 < H (g * h) ^ a := Real.rpow_pos_of_pos hHgh a
  have hpow : H (g * h) ^ a ≤ H g ^ a * H h ^ a := by
    calc
      H (g * h) ^ a ≤ (H g * H h) ^ a :=
        Real.rpow_le_rpow hHgh.le (hm g h) ha
      _ = H g ^ a * H h ^ a := Real.mul_rpow hHg.le hHh.le
  have hdiv : (1 : ℝ) / H g ^ a ≤ H h ^ a / H (g * h) ^ a := by
    refine (div_le_div_iff hX hZ).2 ?_
    calc
      1 * H (g * h) ^ a = H (g * h) ^ a := one_mul _
      _ ≤ H g ^ a * H h ^ a := hpow
      _ = H h ^ a * H g ^ a := mul_comm _ _
  calc
    H g ^ (-a) = 1 / H g ^ a := by
      rw [Real.rpow_neg hHg.le a, one_div]
    _ ≤ H h ^ a / H (g * h) ^ a := hdiv
    _ = H h ^ a * H (g * h) ^ (-a) := by
      rw [Real.rpow_neg hHgh.le a, div_eq_mul_inv]

end BMSZ.Theory.Paper.JAMS
