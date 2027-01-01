import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A linearly growing exponent gives a power of the radius. -/
theorem dyadic_power_factor (a n B : ℕ) (R : ℝ) (hr : (2 : ℝ)^n ≤ 2 * R) :
    (2 : ℝ)^(a + n * B) ≤ (2 : ℝ)^(a + B) * R^B := by
  have hpow : ((2 : ℝ) ^ n) ^ B ≤ (2 * R) ^ B :=
    pow_le_pow_left₀ (by positivity) hr B
  calc
    (2 : ℝ) ^ (a + n * B) = (2 : ℝ) ^ a * ((2 : ℝ) ^ n) ^ B := by
      rw [pow_add, pow_mul]
    _ ≤ (2 : ℝ) ^ a * (2 * R) ^ B :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (2 : ℝ) ^ (a + B) * R ^ B := by
      rw [mul_pow, ← mul_assoc, ← pow_add]

end BMSZ.Theory.Paper.JAMS
