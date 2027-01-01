import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Bounded increments give a linear upper bound. -/
theorem dyadic_exponent_linear (c : ℕ → ℕ) (B : ℕ) (hb : ∀ n : ℕ, c (n+1) ≤ c n + B) (n : ℕ) : c n ≤ c 0 + n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      c (n + 1) ≤ c n + B := hb n
      _ ≤ (c 0 + n * B) + B := Nat.add_le_add_right ih B
      _ = c 0 + (n + 1) * B := by ring

end BMSZ.Theory.Paper.JAMS
