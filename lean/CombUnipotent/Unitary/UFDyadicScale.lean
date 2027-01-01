import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every radius at least one is covered with loss at most two. -/
theorem dyadic_radius (R : ℝ) (hR : 1 ≤ R) : ∃ n : ℕ, R ≤ (2 : ℝ)^n ∧ (2 : ℝ)^n ≤ 2 * R := by
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hR (by norm_num : (1 : ℝ) < 2)
  refine ⟨k + 1, le_of_lt hk', ?_⟩
  have hmul : (2 : ℝ) ^ k * 2 ≤ R * 2 :=
    mul_le_mul_of_nonneg_right hk (by norm_num)
  calc
    (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := pow_succ _ _
    _ ≤ R * 2 := hmul
    _ = 2 * R := by ring

end BMSZ.Theory.Paper.JAMS
