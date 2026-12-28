import CombUnipotent.Theory.SiegelSymActualComplex

/-! # The precise Casimir coefficient in both charts -/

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


variable (D : Picture B n) (b : Bool) (a : ℤ) (x : R.native.K) (i : Fin n)

theorem extract {k α d : ℕ} (h : n + 1 = k) (hd : 2*d = k + α) (p : Polynomials n) :
    response k (exponent α b a) i 1 (D.point b x) p +
      I * response k (exponent α b a) i I (D.point b x) p =
      -eval (D.point b x) (direction (offset n d b) a i p) := by
  rw [response,response,mul_add,add_add_add_comm,combine_rate,
    ← mul_assoc I,← add_mul,combine_slope,transfer h hd]
  rw [direction,edge,smul_eq_C_mul,map_add,map_mul,map_ofNat,map_mul,eval_C,map_mul,D.at_entry]
  change _ = -(2 * _ + _ * (D.point b x (i,i) * _))
  ring

end BMSZ.Theory.SiegelSymGeometry
