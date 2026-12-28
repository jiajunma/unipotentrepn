import CombUnipotent.Theory.GoodIntegralOscillatorTubeBasis

/-! # The two coordinate projections in an orthonormal positive basis -/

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

def projection (v : Point (Fin n) → R.V) : R.V →ₗ[ℂ] Vec n :=
  I • LinearMap.pi (fun i ↦ R.space.B.flip (v i))

def lower : R.V →ₗ[ℂ] Vec n := projection (fun i ↦ R.space.J (e.e i))
def upper : R.V →ₗ[ℂ] Vec n := projection e.e

theorem lower_entry (v : R.V) (i) :
    e.lower v i = I * R.space.B v (R.space.J (e.e i)) := rfl

theorem upper_entry (v : R.V) (i) : e.upper v i = I * R.space.B v (e.e i) := rfl

variable (i j : Point (Fin n))

theorem lower_e : e.lower (e.e i) j = if i = j then 1 else 0 := e.phase i j

theorem upper_e : e.upper (e.e i) j = 0 := by rw [upper_entry,e.orthogonal,mul_zero]

theorem lower_J : e.lower (R.space.J (e.e i)) j = 0 := by
  rw [lower_entry,R.space.B_J,e.orthogonal,map_zero,mul_zero]

theorem upper_J : e.upper (R.space.J (e.e i)) j = if i = j then 1 else 0 := by
  rw [upper_entry,R.space.B_swap (e.e j),e.sign,one_mul,e.phase]
  simp only [eq_comm (a := j) (b := i)]

theorem lower_S (v : R.V) : e.lower (R.space.S v) = e.lower v := by
  funext i
  rw [lower_entry,lower_entry,R.space.S_move,e.negative,e.grade,map_neg,neg_one_mul,neg_neg]

theorem upper_S (v : R.V) : e.upper (R.space.S v) = -e.upper v := by
  funext i
  rw [upper_entry,Pi.neg_apply,upper_entry,R.space.S_move,e.plus,e.grade,
    neg_one_mul,mul_neg]

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
