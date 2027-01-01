import CombUnipotent.Unitary.UFDyadicModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter
open scoped Classical Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- In the low derivative region the first summand already suffices. -/
theorem dyadicTest_low (p L : V → ℝ) (hL : ∀ v, 0 ≤ L v) (n m : ℕ) (h : dyadicTest p L n m) (v : V) (hv : L v ≤ (2 : ℝ)^n * ‖v‖) : ‖v‖ ≤ (2 : ℝ)^m * p v + ((2 : ℝ)^n)⁻¹ * L v := by
  have h1 : ‖v‖ ≤ (2 : ℝ)^m * p v := h v hv
  have h2 : 0 ≤ ((2 : ℝ)^n)⁻¹ * L v :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (by norm_num) n)) (hL v)
  linarith

end BMSZ.Theory.Paper.JAMS
