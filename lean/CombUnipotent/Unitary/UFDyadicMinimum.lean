import CombUnipotent.Unitary.UFDyadicCost
import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- One can use the least exponent at every natural scale. -/
theorem dyadicTest_minimum (p L : V → ℝ) (hp : ∀ v, 0 ≤ p v) (h : ∀ R : ℝ, 1 ≤ R → ∃ A : ℝ, ∀ v : V, L v ≤ R * ‖v‖ → ‖v‖ ≤ A * p v) : ∃ c : ℕ → ℕ, (∀ n, dyadicTest p L n (c n)) ∧ (∀ n m, dyadicTest p L n m → c n ≤ m) := by
  classical
  refine ⟨fun n => Nat.find (dyadicTest_exponent p L hp h n), ?_, ?_⟩
  · intro n
    exact Nat.find_spec (dyadicTest_exponent p L hp h n)
  · intro n m hm
    exact Nat.find_min' (dyadicTest_exponent p L hp h n) hm

end BMSZ.Theory.Paper.JAMS
