import CombUnipotent.Theory.SiegelSymGeometryReconstruct

/-! # The symplectic and sesquilinear forms in paired coordinates -/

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

theorem pairing (v w : R.V) :
    R.space.B v w = I * (e.upper v ⬝ᵥ e.lower w - e.lower v ⬝ᵥ e.upper w) := by
  conv_lhs => rw [← e.reconstruct v]
  simp only [combine,map_sum,LinearMap.sum_apply,map_add,LinearMap.add_apply,
    map_smul,LinearMap.smul_apply,smul_eq_mul,dotProduct,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [R.space.B_swap w,R.space.B_swap w,e.sign,e.lower_entry w,e.upper_entry w]
  linear_combination -(e.upper v i * R.space.B w (R.space.J (e.e i)) +
    e.lower v i * R.space.B w (e.e i)) * Complex.I_sq

theorem lower_star (v : R.V) : e.lower (R.space.J v) = Star.star (e.upper v) := by
  funext i
  rw [lower_entry,R.space.B_J,Pi.star_apply,upper_entry,Complex.star_def,
    map_neg,map_mul,Complex.conj_I,neg_mul,neg_neg]

theorem upper_star (v : R.V) : e.upper (R.space.J v) = Star.star (e.lower v) := by
  funext i
  have h := R.space.B_J v (R.space.J (e.e i))
  rw [e.square] at h
  rw [upper_entry,Pi.star_apply,lower_entry,Complex.star_def,map_mul,← h,Complex.conj_I,
    neg_mul]

theorem pairing_J (v w : R.V) :
    R.space.B v (R.space.J w) =
      I * (e.upper v ⬝ᵥ Star.star (e.upper w) - e.lower v ⬝ᵥ Star.star (e.lower w)) := by
  rw [e.pairing,e.upper_star,e.lower_star]

end GradeBasis

end BMSZ.Theory.SiegelSymGeometry
