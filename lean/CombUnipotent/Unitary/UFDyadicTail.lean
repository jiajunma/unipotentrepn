import CombUnipotent.Unitary.UFDyadicInitial
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A tail bound on jumps extends to a global bound. -/
theorem dyadic_jumps_of_tail (c : ℕ → ℕ) (i : ℕ) (h : ∀ n : ℕ, i ≤ n → c (n+1) ≤ c n + i) : ∃ B : ℕ, ∀ n : ℕ, c (n+1) ≤ c n + B := by
  obtain ⟨M, hM⟩ := dyadic_exponent_prefix c i
  refine ⟨M + i, ?_⟩
  intro n
  by_cases hn : n < i
  · have h₁ := hM n hn
    omega
  · have h₂ := h n (Nat.le_of_not_gt hn)
    omega

end BMSZ.Theory.Paper.JAMS
