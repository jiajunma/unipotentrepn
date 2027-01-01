import CombUnipotent.Annihilator.SeriesRayBlock
import Mathlib.LinearAlgebra.Vandermonde

/-! # The exact alternating expansion of a linear block

Work on the chamber in which the signed logarithms of the chosen
eigenvalues are ordered. This permits termwise differential tests
before any limit is taken.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
variable {n : ℕ}

/-- The eigenvalues of a block after choosing reciprocals. -/
def rayEigen (s : Fin n → Bool) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  raySign (s i) * Real.exp (u i)

/-- The sign converting the chosen Vandermonde orientation to absolute differences. -/
def rayOrientation (s : Fin n → Bool) : ℝ :=
  ∏ p ∈ rayPairs n, -raySign (s p.1)

/-- The logarithm of the common denominator of the block. -/
def rayMeanLog (u : Fin n → ℝ) : ℝ :=
  ∑ p ∈ rayPairs n, (u p.1 + u p.2) / 2

/-- The sign of one term, including its power signs. -/
def rayWeight (s : Fin n → Bool) (π : Equiv.Perm (Fin n)) : ℝ :=
  ((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ i, raySign (s (π i)) ^ i.val

/-- The exponent of the corresponding determinant term. -/
def rayPowerLog (u : Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, (i.val : ℝ) * u (π i)

end BMSZ.Counting.Continuation.AV.Packet
