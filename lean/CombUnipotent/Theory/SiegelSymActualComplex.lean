import CombUnipotent.Theory.SiegelSymActualScalar

/-! # The quadratic term of the moving graph -/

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


variable (D : Picture B n) (b : Bool) (x : R.native.K) (i : Fin n)

theorem combine_shift (r s : Fin n) :
    shift i 1 (D.point b x) (r,s) + I * shift i I (D.point b x) (r,s) =
      -(2 * (D.point b x (i,r) * D.point b x (i,s))) := by
  simp only [shift,root,Matrix.single_apply,Picture.point,D.sym x r i,
    map_one,Complex.conj_I]
  split <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem combine_rate (p : Polynomials n) :
    rate (D.point b x) (shift i 1 (D.point b x)) p +
      I * rate (D.point b x) (shift i I (D.point b x)) p =
      -(2 * eval (D.point b x) (quadratic i p)) := by
  rw [rate_combine,rate,Fintype.sum_prod_type,quadratic]
  simp only [combine_shift,map_sum,map_mul,D.at_entry,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  change -(2 * (D.point b x (i,r) * D.point b x (i,s))) * _ =
    -(2 * (D.point b x (i,r) * D.point b x (i,s) * _))
  ring

end BMSZ.Theory.SiegelSymGeometry
