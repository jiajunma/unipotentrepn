import CombUnipotent.Annihilator.SeriesRayData
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Interval.Finset.Fin

/-! # The real two-axis determinant factors in a linear block -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open scoped Classical

/-- A bit records a change of sign, or the choice of reciprocal in a logarithm. -/
def raySign (s : Bool) : ℝ := if s then -1 else 1

/-- The absolute two-axis factor with the geometric mean in the denominator. -/
def rayFactor (s r : Bool) (u v : ℝ) : ℝ :=
  |raySign s * Real.exp u - raySign r * Real.exp v| /
    Real.sqrt |(raySign s * Real.exp u) * (raySign r * Real.exp v)|

/-- The remaining factor after extraction of the ordered exponential. -/
def rayCorrection (s r : Bool) (u v : ℝ) : ℝ :=
  |raySign s - raySign r * Real.exp (v - u)|

variable {n : ℕ}

/-- The strict pairs in the chosen order of one block. -/
def rayPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

/-- Product of the determinant factors of the block before the inducing sign. -/
def rayBlock (s : Fin n → Bool) (u : Fin n → ℝ) : ℝ :=
  ∏ p ∈ rayPairs n, rayFactor (s p.1) (s p.2) (u p.1) (u p.2)

/-- The normalized block factor. -/
def rayRest (s : Fin n → Bool) (u : Fin n → ℝ) : ℝ :=
  ∏ p ∈ rayPairs n, rayCorrection (s p.1) (s p.2) (u p.1) (u p.2)

/-- The ordered logarithmic contribution of the whole block. -/
def rayBlockLog (u : Fin n → ℝ) : ℝ :=
  ∑ p ∈ rayPairs n, (u p.1 - u p.2) / 2

end BMSZ.Counting.Continuation.AV.Packet
