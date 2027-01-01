import CombUnipotent.Annihilator.SeriesRayMarks
import CombUnipotent.Annihilator.SeriesRayValues

/-! # Ordered assignments in the all-linear trace -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open scoped Classical

variable {ι : Type} {n : ℕ}

/-- A permutation of axes and the choice of reciprocals on the original axes. -/
abbrev rayChoice (ι : Type) := Equiv.Perm ι × (ι → Bool)

/-- The real vector of doubled absolute exponents. -/
def rayAxis (A : ι → ℕ) (i : ι) : ℝ := A i

variable (m l : Fin n → ℕ) (e : ι ≃ raySlots (raySize m l))

/-- Use one reference bijection to range over all the labelled placements. -/
def rayPlace (p : rayChoice ι) : ι ≃ raySlots (raySize m l) :=
  p.1.trans e

/-- The dominant exponent of a summand, doubled. -/
def rayVector (p : rayChoice ι) : ι → ℝ :=
  rayExponent (raySize m l) (rayPlace m l e p) p.2

variable [Fintype ι]

/-- Each block is listed in decreasing order of its chosen logarithms. -/
def rayChoices (A : ι → ℕ) (b : ι → ℝ) : Finset (rayChoice ι) :=
  Finset.univ.filter fun p ↦ rayOrder (raySize m l) (rayPlace m l e p) p.2 (rayAxis A) b

/-- Original positions carrying the determinant sign in this summand. -/
def rayAxes (p : rayChoice ι) : Finset ι :=
  raySupport m l (rayPlace m l e p)

/-- The inducing sign and the common scalar of a summand. -/
def rayScalar (c : ℂ) (p : rayChoice ι) (s : ι → Bool) : ℂ :=
  c * cubeWord (rayAxes m l e p) s

/-- Keep the exact normalized factors, including at nonleading assignments. -/
def rayAmplitude (A : ι → ℕ) (b : ι → ℝ) (c : ℂ) (p : rayChoice ι)
    (s : ι → Bool) (t : ℝ) : ℂ :=
  rayScalar m l e c p s *
    ((rayRemainder (raySize m l) (rayPlace m l e p) p.2 s (axisPath (rayAxis A) b t) : ℝ) : ℂ)

/-- The product of normalized differences in (S6) summed over ordered assignments. -/
def raySeries (A : ι → ℕ) (b : ι → ℝ) (c : ℂ) (s : ι → Bool) (t : ℝ) : ℂ :=
  ∑ p ∈ rayChoices m l e A b,
    rayScalar m l e c p s *
      ((rayFactors (raySize m l) (rayPlace m l e p) p.2 s (axisPath (rayAxis A) b t) : ℝ) : ℂ)

end BMSZ.Counting.Continuation.AV.Packet
