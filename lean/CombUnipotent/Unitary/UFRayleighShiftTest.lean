import CombUnipotent.Unitary.UFRayleighShift
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical InnerProductSpace Topology

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A seminorm bound passes to the centered operator. -/
theorem rayleigh_shift_test (T : V →ₗ[ℝ] V) (β : ℝ) (p : V → ℝ) (ha : ∀ x y, p (x + y) ≤ p x + p y) (hS : ∀ (a : ℝ) (x : V), p (a • x) = |a| * p x) (B : ℝ) (hB : ∀ x, p (T x) ≤ B * p x) (v : V) : p ((rayleighShift T β) v) ≤ (B + |β|) * p v := by
  rw [rayleigh_shift, sub_eq_add_neg, ← neg_smul]
  refine le_trans (ha (T v) ((-β) • v)) ?_
  rw [hS (-β) v, abs_neg, add_mul]
  exact add_le_add (hB v) le_rfl

end BMSZ.Theory.Paper.JAMS
