import CombUnipotent.Unitary.UFHSModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix
open scoped Classical Topology Matrix.Norms.Frobenius

variable {I K G V : Type} [Fintype I] [DecidableEq I] [Group K] [Group G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Submultiplicativity of the squared matrix norm. -/
theorem hsMatrixSquare_mul_le (X : Matrix I I ℂ) (Y : Matrix I I ℂ) :
    hsMatrixSquare (X * Y) ≤ hsMatrixSquare X * hsMatrixSquare Y := by
  unfold hsMatrixSquare
  simpa only [mul_pow] using
    pow_le_pow_left₀ (norm_nonneg (X * Y)) (Matrix.frobenius_norm_mul X Y) 2

end BMSZ.Theory.Paper.JAMS
