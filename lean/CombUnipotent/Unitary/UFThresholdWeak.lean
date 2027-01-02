import CombUnipotent.Unitary.UFThresholdModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A smaller tolerance meets both prescribed old error tests. -/
theorem rayleigh_threshold_weak (R : ℕ → V → ℝ → Prop) (hr : ∀ i v a b, a ≤ b → R i v a → R i v b) (i : ℕ) (v : V) (a b : ℝ) (h : R i v (min a b)) : R i v a ∧ R i v b := by
  exact ⟨hr i v (min a b) a (min_le_left a b) h,
    hr i v (min a b) b (min_le_right a b) h⟩

end BMSZ.Theory.Paper.JAMS
