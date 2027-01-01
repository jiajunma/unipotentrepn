import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Combine the two ordered product estimates. -/
theorem defining_height_arithmetic (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : 1 + a * c + d * b ≤ (1 + a + b) * (1 + c + d) := by
  linarith [mul_nonneg ha hd, mul_nonneg hb hc]

end BMSZ.Theory.Paper.JAMS
