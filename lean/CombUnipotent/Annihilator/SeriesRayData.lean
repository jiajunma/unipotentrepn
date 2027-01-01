import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-! # A separating path for the real axis test

Use doubled exponents. The first coefficient of the path is the
nonincreasing absolute string vector. The second separates its ties.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet

variable {ι : Type}

/-- The logarithms of the absolute axis values along the path. -/
def axisPath (a b : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  2 * (t ^ 2 * a i + t * b i)

variable [Fintype ι]

/-- The logarithm of a monomial with doubled exponent vector x. -/
def axisLog (a b x : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, x i * axisPath a b t i / 2

/-- The ratio of this monomial to the distinguished one. -/
def axisRatio (a b x : ι → ℝ) (t : ℝ) : ℝ :=
  Real.exp (axisLog a b x t - axisLog a b a t)

end BMSZ.Counting.Continuation.AV.Packet
