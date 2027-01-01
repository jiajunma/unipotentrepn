import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Normalization makes the scaled test smaller than the reciprocal threshold. -/
theorem dyadic_witness_test (p : V → ℝ) (hpS : ∀ (a : ℝ) (v : V), 0 < a → p (a • v) = a * p v) (a i : ℕ) (v : V) (h : 0 < ‖v‖) (hv : (2 : ℝ)^(a+i) * p v < ‖v‖) : (2 : ℝ)^a * p (‖v‖⁻¹ • v) < ((2 : ℝ)^i)⁻¹ := by
  have hi : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hC : (0 : ℝ) < ‖v‖ * (2 : ℝ) ^ i := mul_pos h hi
  have e1 : (‖v‖ * (2 : ℝ) ^ i) * ((2 : ℝ) ^ a * (‖v‖⁻¹ * p v)) =
      (2 : ℝ) ^ (a + i) * p v := by
    calc
      (‖v‖ * (2 : ℝ) ^ i) * ((2 : ℝ) ^ a * (‖v‖⁻¹ * p v)) =
          (‖v‖ * ‖v‖⁻¹) * ((2 : ℝ) ^ a * (2 : ℝ) ^ i * p v) := by ring
      _ = (2 : ℝ) ^ a * (2 : ℝ) ^ i * p v := by
          rw [mul_inv_cancel₀ (ne_of_gt h), one_mul]
      _ = (2 : ℝ) ^ (a + i) * p v := by
          rw [pow_add]
  have e2 : (‖v‖ * (2 : ℝ) ^ i) * ((2 : ℝ) ^ i)⁻¹ = ‖v‖ := by
    calc
      (‖v‖ * (2 : ℝ) ^ i) * ((2 : ℝ) ^ i)⁻¹ =
          ‖v‖ * ((2 : ℝ) ^ i * ((2 : ℝ) ^ i)⁻¹) := by ring
      _ = ‖v‖ := by
          rw [mul_inv_cancel₀ (ne_of_gt hi), mul_one]
  have hmul : (‖v‖ * (2 : ℝ) ^ i) * ((2 : ℝ) ^ a * (‖v‖⁻¹ * p v)) <
      (‖v‖ * (2 : ℝ) ^ i) * ((2 : ℝ) ^ i)⁻¹ := by
    rw [e1, e2]
    exact hv
  rw [hpS _ _ (inv_pos.mpr h)]
  by_contra hcon
  have hle : (‖v‖ * (2 : ℝ) ^ i) * ((2 : ℝ) ^ i)⁻¹ ≤
      (‖v‖ * (2 : ℝ) ^ i) * ((2 : ℝ) ^ a * (‖v‖⁻¹ * p v)) :=
    mul_le_mul_of_nonneg_left (not_lt.mp hcon) (le_of_lt hC)
  linarith

end BMSZ.Theory.Paper.JAMS
