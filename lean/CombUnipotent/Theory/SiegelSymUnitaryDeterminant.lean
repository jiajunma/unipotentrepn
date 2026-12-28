import CombUnipotent.Theory.SiegelSymUnitaryStabilizer

/-! # The graph determinant and the squared grading character -/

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

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace GradeBasis
variable (e : GradeBasis R n)
variable (u : F.Coordinates k)

variable (x : R.native.K)

theorem det_rotation : (e.rotation u x).det = Quat.det R x := by
  have hu : e.rotation u x * e.bottom u x = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (e.bottom_unitary u x)
  have he := congrArg Matrix.det hu
  rw [Matrix.det_mul,bottom,e.character,Matrix.det_one] at he
  exact (eq_inv_of_mul_eq_one_left he).trans (inv_inv _)

def delta (R : ClassicalGroup) : R.native.K →* ℂ := (Quat.det R) ^ 2

theorem delta_apply (x : R.native.K) : delta R x = Quat.det R x ^ 2 :=
  MonoidHom.pow_apply _ _ _

theorem determinant : (e.Z u x).det = (e.Z u 1).det * delta R x := by
  have h := e.rotated u x 1
  rw [one_mul] at h
  rw [h,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,e.det_rotation,delta_apply]
  ring

include e in
theorem delta_trivial (hx : x.val ∈ u.frame.native.large) : delta R x = 1 := by
  have he := e.determinant u x
  rw [(e.stabilizer u x).mpr hx] at he
  have hn : (e.Z u 1).det ≠ 0 := by
    have hh := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff.mp (e.unitary u 1))
    rw [Matrix.det_mul,Matrix.det_one] at hh
    exact left_ne_zero_of_mul (hh.trans_ne one_ne_zero)
  exact mul_left_cancel₀ hn (he.symm.trans (mul_one _).symm)

end GradeBasis

end BMSZ.Theory.SiegelSymGeometry
