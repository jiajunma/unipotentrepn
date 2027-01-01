import CombUnipotent.Unitary.UFDyadicWitness
import CombUnipotent.Unitary.UFDyadicPositive
import CombUnipotent.Unitary.UFDyadicNormalize
import CombUnipotent.Unitary.UFDyadicRescaleL
import CombUnipotent.Unitary.UFDyadicRescaleP
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Each jump supplies a normalized vector with both estimates. -/
theorem dyadic_normalized_witness (p L : V → ℝ) (hp : ∀ v, 0 ≤ p v) (hpS : ∀ (a : ℝ) (v : V), 0 < a → p (a • v) = a * p v) (hLS : ∀ (a : ℝ) (v : V), 0 < a → L (a • v) = a * L v) (c : ℕ → ℕ) (hmin : ∀ n m : ℕ, dyadicTest p L n m → c n ≤ m) (n i : ℕ) (hj : c n + i < c (n+1)) : ∃ w : V, ‖w‖ = 1 ∧ ((2 : ℝ)^n)⁻¹ * L w ≤ 2 ∧ (2 : ℝ)^(c n) * p w < ((2 : ℝ)^i)⁻¹ := by
  obtain ⟨v, hvL, hvp⟩ := dyadic_jump_vector p L c hmin n i hj
  have hpos : 0 < ‖v‖ := dyadic_witness_pos p hp (c n + i) v hvp
  refine ⟨‖v‖⁻¹ • v, dyadic_unit_norm v hpos, ?_, ?_⟩
  · exact dyadic_witness_derivative L hLS n v hpos hvL
  · exact dyadic_witness_test p hpS (c n) i v hpos hvp

end BMSZ.Theory.Paper.JAMS
