import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A large jump at the least exponent supplies a strict witness. -/
theorem dyadic_jump_vector (p L : V → ℝ) (c : ℕ → ℕ) (hmin : ∀ n m : ℕ, dyadicTest p L n m → c n ≤ m) (n i : ℕ) (hj : c n + i < c (n+1)) : ∃ v : V, L v ≤ (2 : ℝ)^(n+1) * ‖v‖ ∧ (2 : ℝ)^(c n + i) * p v < ‖v‖ := by
  by_contra h
  have htest : dyadicTest p L (n + 1) (c n + i) := by
    intro v hv
    apply le_of_not_gt
    intro hlt
    exact h ⟨v, hv, hlt⟩
  have hle : c (n + 1) ≤ c n + i := hmin (n + 1) (c n + i) htest
  exact (not_le_of_gt hj) hle

end BMSZ.Theory.Paper.JAMS
