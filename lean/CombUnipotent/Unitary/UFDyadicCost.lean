import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every fixed-radius bound supplies a natural exponent. -/
theorem dyadicTest_exponent (p L : V → ℝ) (hp : ∀ v, 0 ≤ p v) (h : ∀ R : ℝ, 1 ≤ R → ∃ A : ℝ, ∀ v : V, L v ≤ R * ‖v‖ → ‖v‖ ≤ A * p v) (n : ℕ) : ∃ m : ℕ, dyadicTest p L n m := by
  have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  obtain ⟨A, hA⟩ := h ((2 : ℝ) ^ n) h2n
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt A (by norm_num : (1 : ℝ) < 2)
  refine ⟨m, ?_⟩
  intro v hv
  exact (hA v hv).trans (mul_le_mul_of_nonneg_right (le_of_lt hm) (hp v))

end BMSZ.Theory.Paper.JAMS
