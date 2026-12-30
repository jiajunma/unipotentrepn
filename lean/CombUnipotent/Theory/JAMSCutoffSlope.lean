import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Scalar derivatives and the square of a truncated weight -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Filter Topology
open scoped ComplexConjugate

theorem cutoff_square_difference {s t e : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (he : 0 ≤ e)
    (h : |t - s| ≤ e) :
    |t ^ 2 - s ^ 2| ≤ 2 * e * s + e ^ 2 := by
  have hts : t - s ≤ e := (abs_le.mp h).2
  have hsum : t + s ≤ 2 * s + e := by linarith
  calc
    |t ^ 2 - s ^ 2| = |t - s| * (t + s) := by
      rw [show t ^ 2 - s ^ 2 = (t - s) * (t + s) by ring, abs_mul,
        abs_of_nonneg (by linarith : 0 ≤ t + s)]
    _ ≤ e * (2 * s + e) := mul_le_mul h hsum (by linarith) he
    _ = 2 * e * s + e ^ 2 := by ring

end BMSZ.Theory.Paper.JAMS.Minimal
