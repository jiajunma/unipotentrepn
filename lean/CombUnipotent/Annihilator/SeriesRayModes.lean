import CombUnipotent.Annihilator.SeriesRayAlternant
import CombUnipotent.Annihilator.SeriesRayPlacement
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # The exponential terms of the ordered Vandermonde products -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open scoped Classical

variable {ι β : Type} {n : ℕ}

/-- One permutation for the determinant expansion of each block. -/
abbrev rayMode (k : β → ℕ) :=
  ∀ z : β, Equiv.Perm (Fin (k z + 1))

/-- The actual exponent after division by the common geometric means. -/
def rayFrequency (π : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) : ℝ :=
  ((π.symm j).val : ℝ) - (n : ℝ) / 2

/-- Pair a list of actual exponents with the logarithms. -/
def rayPairing [Fintype ι] (x u : ι → ℝ) : ℝ := ∑ i, x i * u i

/-- The orientation and the sign of one term in the alternant. -/
def rayModeSign (s : Fin n → Bool) (π : Equiv.Perm (Fin n)) : ℝ :=
  rayOrientation s * rayWeight s π

variable (k : β → ℕ) (e : ι ≃ raySlots k)

/-- Read the frequency at a slot before the reciprocal choices. -/
def rayProfile (π : rayMode k) (p : raySlots k) : ℝ :=
  rayFrequency (π p.1) p.2

/-- Actual exponents on the original axes, including reciprocal choices. -/
def rayPlaced (δ : ι → Bool) (π : rayMode k) (i : ι) : ℝ :=
  raySign (δ i) * rayProfile k π (e i)

/-- The determinant coefficient of one product term. -/
def rayModeCoefficient [Fintype β] (s : ι → Bool) (π : rayMode k) : ℝ :=
  ∏ z, rayModeSign (raySigns k e s z) (π z)

/-- The exponential polynomial agreeing with the product on the chosen chamber. -/
def rayModeSum [Fintype ι] [Fintype β] (δ s : ι → Bool) (u : ι → ℝ) : ℝ :=
  ∑ π : rayMode k, rayModeCoefficient k e s π * Real.exp (rayPairing (rayPlaced k e δ π) u)

end BMSZ.Counting.Continuation.AV.Packet
