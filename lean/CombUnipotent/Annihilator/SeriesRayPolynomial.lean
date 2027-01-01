import CombUnipotent.Annihilator.SeriesRayMultiplier

/-! # All-linear traces as functions of independent logarithms -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open scoped Classical

variable {ι : Type} [Fintype ι] {n : ℕ}
    (m l : Fin n → ℕ) (e : ι ≃ raySlots (raySize m l))

/-- Each summand uses a reciprocal choice and one permutation per block. -/
abbrev rayTermIndex (ι : Type) (m l : Fin n → ℕ) :=
  rayChoice ι × rayMode (raySize m l)

/-- Keep the order chosen by the path fixed while varying the logarithms. -/
def rayTermSet (A : ι → ℕ) (b : ι → ℝ) : Finset (rayTermIndex ι m l) :=
  rayChoices m l e A b ×ˢ Finset.univ

/-- The exponent of an individual term of the full expansion. -/
def rayTermVector (q : rayTermIndex ι m l) : ι → ℝ :=
  rayPlaced (raySize m l) (rayPlace m l e q.1) q.1.2 q.2

/-- The product coefficient before applying the even differential factors. -/
def rayTermCoeff (c : ℂ) (s : ι → Bool) (q : rayTermIndex ι m l) : ℂ :=
  rayScalar m l e c q.1 s *
    ((rayModeCoefficient (raySize m l) (rayPlace m l e q.1) s q.2 : ℝ) : ℂ)

/-- The complete finite exponential polynomial in independent variables. -/
def rayPolynomial (A : ι → ℕ) (b : ι → ℝ) (c : ℂ) (s : ι → Bool) : (ι → ℝ) → ℂ :=
  rayExpSum (rayTermSet m l e A b) (rayTermVector m l e) (rayTermCoeff m l e c s)

/-- Formula (S6) with the trace of the residual test included in the scalar. -/
def rayTrace (A : ι → ℕ) (b : ι → ℝ) (c : ℂ) (s : ι → Bool) (u : ι → ℝ) : ℂ :=
  ∑ p ∈ rayChoices m l e A b, rayScalar m l e c p s *
    ((rayFactors (raySize m l) (rayPlace m l e p) p.2 s u : ℝ) : ℂ)

end BMSZ.Counting.Continuation.AV.Packet
