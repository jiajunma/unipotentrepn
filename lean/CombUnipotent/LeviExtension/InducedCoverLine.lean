import CombUnipotent.LeviExtension.InducedCoverModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter Set
open scoped Classical Topology

variable {H M E W κ : Type} [Group H] [Monoid M] [AddCommGroup E] [Module ℝ E]
  [Fintype κ] [DecidableEq κ]

/-- The power law follows along each real line. -/
theorem radical_power_line (n : E → M) (h0 : n 0 = 1) (hl : ∀ (x : E) (r t : ℝ), n (r • x) * n (t • x) = n ((r + t) • x)) (x : E) (k : ℕ) : n x ^ k = n ((k : ℝ) • x) := by
  induction k with
  | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_smul, h0]
  | succ k ih =>
      rw [pow_succ, ih]
      have h := hl x (k : ℝ) 1
      rw [one_smul] at h
      rw [Nat.cast_succ]
      exact h

end BMSZ.Theory.LeviExtension
