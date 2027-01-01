import CombUnipotent.Unitary.UFDyadicTail
import CombUnipotent.Unitary.UFDyadicPolynomial
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Failure of the polynomial bound forces arbitrarily late jumps. -/
theorem dyadic_large_jump (p L : V → ℝ) (hp : ∀ v, 0 ≤ p v) (c : ℕ → ℕ) (hc : ∀ n : ℕ, dyadicTest p L n (c n)) (hf : ¬ polynomialTest p L) (i : ℕ) : ∃ n : ℕ, i ≤ n ∧ c n + i < c (n+1) := by
  by_contra h
  have htail : ∀ n : ℕ, i ≤ n → c (n + 1) ≤ c n + i := by
    intro n hn
    have hnot : ¬ c n + i < c (n + 1) := by
      intro hlt
      exact h ⟨n, hn, hlt⟩
    omega
  obtain ⟨B, hB⟩ := dyadic_jumps_of_tail c i htail
  exact hf (polynomialTest_of_bounded_jumps p L hp c hc B hB)

end BMSZ.Theory.Paper.JAMS
