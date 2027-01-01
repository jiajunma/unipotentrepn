import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The normalized derivative bound loses one factor of two. -/
theorem dyadic_witness_derivative (L : V → ℝ) (hLS : ∀ (a : ℝ) (v : V), 0 < a → L (a • v) = a * L v) (n : ℕ) (v : V) (h : 0 < ‖v‖) (hv : L v ≤ (2 : ℝ)^(n+1) * ‖v‖) : ((2 : ℝ)^n)⁻¹ * L (‖v‖⁻¹ • v) ≤ 2 := by
  have hnorm : 0 < ‖v‖ := h
  have hpow : 0 < (2 : ℝ)^n := by positivity
  rw [hLS (‖v‖⁻¹) v (inv_pos.mpr hnorm)]
  have hden : 0 < (2 : ℝ)^n * ‖v‖ := mul_pos hpow hnorm
  have heq : ((2 : ℝ)^n)⁻¹ * (‖v‖⁻¹ * L v) =
      L v / ((2 : ℝ)^n * ‖v‖) := by
    field_simp [hpow.ne', hnorm.ne'] <;> ring
  rw [heq]
  apply (div_le_iff₀ hden).2
  calc
    L v ≤ (2 : ℝ)^(n+1) * ‖v‖ := hv
    _ = 2 * ((2 : ℝ)^n * ‖v‖) := by rw [pow_succ]; ring

end BMSZ.Theory.Paper.JAMS
