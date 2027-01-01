import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Any finite initial segment of the successor values is bounded. -/
theorem dyadic_exponent_prefix (c : ℕ → ℕ) (i : ℕ) : ∃ M : ℕ, ∀ n : ℕ, n < i → c (n+1) ≤ M := by
  induction i with
  | zero =>
      refine ⟨0, ?_⟩
      intro n hn
      omega
  | succ i ih =>
      rcases ih with ⟨M, hM⟩
      refine ⟨max M (c (i + 1)), ?_⟩
      intro n hn
      by_cases hni : n < i
      · exact le_trans (hM n hni) (Nat.le_max_left _ _)
      · have hni' : n = i := by omega
        subst n
        exact Nat.le_max_right _ _

end BMSZ.Theory.Paper.JAMS
