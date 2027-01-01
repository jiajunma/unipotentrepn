import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Outside the low derivative region the second summand suffices. -/
theorem dyadicTest_high (p L : V → ℝ) (hp : ∀ v, 0 ≤ p v) (n m : ℕ) (v : V) (hv : (2 : ℝ)^n * ‖v‖ < L v) : ‖v‖ ≤ (2 : ℝ)^m * p v + ((2 : ℝ)^n)⁻¹ * L v := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hlt : ‖v‖ < ((2 : ℝ) ^ n)⁻¹ * L v := by
    calc
      ‖v‖ = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * ‖v‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpow), one_mul]
      _ < ((2 : ℝ) ^ n)⁻¹ * L v :=
        mul_lt_mul_of_pos_left hv (inv_pos.mpr hpow)
  have hnonneg : 0 ≤ (2 : ℝ) ^ m * p v :=
    mul_nonneg (by positivity) (hp v)
  linarith

end BMSZ.Theory.Paper.JAMS
