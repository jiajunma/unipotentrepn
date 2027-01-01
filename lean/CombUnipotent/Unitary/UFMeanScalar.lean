import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical Topology

variable {K V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Convex combinations preserve the scalar upper bound. -/
theorem compact_residual_scalar (s t x y C E : ℝ) (hs : s ≤ x*C+E) (ht : t ≤ y*C+E) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : a*s+b*t ≤ (a*x+b*y)*C+E := by
  have h := add_le_add (mul_le_mul_of_nonneg_left hs ha) (mul_le_mul_of_nonneg_left ht hb)
  calc
    a * s + b * t ≤ a * (x * C + E) + b * (y * C + E) := h
    _ = (a * x + b * y) * C + (a + b) * E := by ring
    _ = (a * x + b * y) * C + E := by rw [hab]; ring

end BMSZ.Theory.Paper.JAMS
