import CombUnipotent.Unitary.UFDyadicLinear
import CombUnipotent.Unitary.UFDyadicFactor
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Bounded jumps control the dyadic cost uniformly. -/
theorem dyadic_exponent_cost (c : ℕ → ℕ) (B : ℕ) (hb : ∀ n : ℕ, c (n+1) ≤ c n + B) (n : ℕ) (R : ℝ) (hr : (2 : ℝ)^n ≤ 2 * R) : (2 : ℝ)^(c n) ≤ (2 : ℝ)^(c 0 + B) * R^B := by
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (dyadic_exponent_linear c B hb n)).trans
    (dyadic_power_factor (c 0) n B R hr)

end BMSZ.Theory.Paper.JAMS
