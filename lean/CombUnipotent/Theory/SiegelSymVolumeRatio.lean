import CombUnipotent.Theory.SiegelSymTangentPath

/-! # The moving bottom block -/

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

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Adapted
variable {D : Picture B n} (E : Adapted D)

variable {x y : R.native.K} {g : R.G} {p : u.frame.native.large}
  (he : x.val * g = p.val * y.val)
include he

theorem determinant :
    (E.move E.bottom x g).det =
      (Quat.det R y)⁻¹ * SiegelCharacter.determinant u.frame.native p⁻¹ * Quat.det R x := by
  rw [move,he,E.toFrame.product,Matrix.det_mul,Matrix.det_mul,E.toFrame.det,
    Matrix.det_nonsing_inv,Ring.inverse_eq_inv,E.compact,E.compact,inv_inv]
  rfl

theorem norm :
    ‖(E.move E.bottom x g).det‖ = ‖SiegelCharacter.determinant u.frame.native p⁻¹‖ := by
  rw [E.determinant he,norm_mul,norm_mul,norm_inv,Quat.unitary,Quat.unitary,inv_one,
    one_mul,mul_one]

theorem reciprocal :
    ‖(E.move E.bottom x g).det‖ * ‖SiegelCharacter.determinant u.frame.native p‖ = 1 := by
  rw [E.norm he,← norm_mul,← map_mul,inv_mul_cancel,map_one,norm_one]

theorem nonzero : (E.move E.bottom x g).det ≠ 0 :=
  norm_ne_zero_iff.mp (left_ne_zero_of_mul_eq_one (E.reciprocal he))

end Adapted

end BMSZ.Theory.SiegelSymGeometry
