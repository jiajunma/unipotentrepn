import CombUnipotent.Theory.GoodIntegralOscillatorTubeSimple
import CombUnipotent.Theory.GoodIntegralOscillatorPfCovariance

/-! # The Pfaffian as the compact grading character -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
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

namespace GradeBasis
variable (e : GradeBasis R n)
variable (u : F.Coordinates k)

open MvPolynomial
open Pf

variable (b : Bool) (x : R.native.K)

theorem det_rotation : (e.rotation u x).det = Quat.det R x := by
  have hu : e.rotation u x * e.bottom u x = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (e.bottom_unitary u x)
  have he := congrArg Matrix.det hu
  rw [Matrix.det_mul,bottom,e.character,Matrix.det_one] at he
  exact (eq_inv_of_mul_eq_one_left he).trans (inv_inv _)

def orientation (b : Bool) (M : MatrixSpace n) := Matrix.of (Picture.orientMatrix b M)

theorem orientation_det (M : MatrixSpace n) :
    (orientation b M).det = star b M.det := by
  cases b
  · rfl
  change (Mᴴᵀ).det = conj M.det
  rw [Matrix.det_transpose,Matrix.det_conjTranspose,Complex.star_def]

theorem orientation_mul (M N : MatrixSpace n) :
    orientation b (M*N) = orientation b M * orientation b N := by
  cases b
  · rfl
  change (M*N)ᴴᵀ = Mᴴᵀ * Nᴴᵀ
  rw [Matrix.conjTranspose_mul,Matrix.transpose_mul]

theorem orientation_transpose (M : MatrixSpace n) :
    orientation b Mᵀ = (orientation b M)ᵀ := rfl

def argument : MatrixSpace n := (2:ℂ)⁻¹ • orientation b (e.Z u x)

theorem argument_point : flatten (e.argument u b x) = e.point u b x := by
  funext j
  change (2:ℂ)⁻¹ * star b (e.Z u x j.1 j.2) = star b (e.Z u x j.1 j.2) / 2
  rw [div_eq_mul_inv,mul_comm]

theorem argument_rotate : e.argument u b x =
    (orientation b (e.rotation u x))ᵀ * e.argument u b 1 * orientation b (e.rotation u x) := by
  have he := e.rotated u x 1
  rw [one_mul] at he
  rw [argument,he,orientation_mul,orientation_mul,orientation_transpose,
    argument,mul_smul_comm,smul_mul_assoc]

theorem full_pfaffian : eval (e.point u b x) (principalPfaffian n n) =
    star b (Quat.det R x) * eval (e.point u b 1) (principalPfaffian n n) := by
  rw [← e.argument_point,← e.argument_point u b 1,e.argument_rotate u b x,
    Pf.covariance,orientation_det,e.det_rotation]

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
