import CombUnipotent.Theory.SiegelSymAmplitudeFirst

/-! # Complexifying the genuine scalar derivative -/

noncomputable section

namespace BMSZ.Theory.SiegelSymGeometry
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open ClassicalGroup.Family.SiegelFactors
open SiegelSymSpectrum
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum
open GradeBasis
open SiegelCharacter (determinant sign)
open SiegelFrobenius (weight)
open SiegelGraph (Tangent)
open GoodIntegral
open SiegelSymmetric (Slot)
open Fischer.Variation (rate chain rate_combine)
open MvPolynomial
open SiegelSymCasimir (edge quadratic direction)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}


theorem combine_slope (k : ℕ) (m : ℤ) (z : ℂ) :
    slope k m (conj 1 * z) + I * slope k m (conj I * z) =
      -(((k:ℂ) + m)/2 * z) := by
  simp [slope]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem transfer {k α d : ℕ} (h : n + 1 = k) (hd : 2*d = k + α)
    (b : Bool) (a : ℤ) :
    ((k:ℂ) + exponent α b a) / 2 = (offset n d b : ℂ) - 2*a := by
  have hi : (k:ℤ) + exponent α b a = 2 * (offset n d b - 2*a) := by
    unfold offset exponent
    split <;> omega
  rw [← Int.cast_natCast (R := ℂ) k,← Int.cast_add,hi]
  push_cast
  ring

end BMSZ.Theory.SiegelSymGeometry
