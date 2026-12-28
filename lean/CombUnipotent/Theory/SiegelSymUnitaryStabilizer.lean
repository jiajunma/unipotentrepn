import CombUnipotent.Theory.SiegelSymUnitaryRotation

/-! # The graph fibre is exactly the compact parabolic -/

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

theorem equal_translation (hx : e.Z u x = e.Z u 1) (v : Vec n) :
    e.translate u x v = e.translate u 1 v := by
  apply e.injective
  refine Prod.ext ?_ ?_
  · change e.upper (e.translate u x v) = e.upper (e.translate u 1 v)
    rw [e.negative_part,e.negative_part,hx]
  exact (e.positive u x v).trans (e.positive u 1 v).symm

theorem fixes_plane (hx : e.Z u x = e.Z u 1) :
    x.val⁻¹ ∈ u.frame.native.large := by
  apply (u.frame.native.parabolic _).mpr
  intro v hv
  obtain ⟨w,hw⟩ := (e.frame u).basis.surjective ⟨v,hv⟩
  have he := e.equal_translation u x hx (e.bottom u x *ᵥ w)
  rw [translate,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (e.lower_unit u x),
    Matrix.one_mulVec,hw,translate,Subgroup.coe_one,inv_one,map_one] at he
  change (rep R x.val⁻¹).val v ∈ _
  rw [he]
  exact Subtype.prop _

theorem invariant {y : R.native.K} (hy : y.val ∈ u.frame.native.large) (x : R.native.K) :
    e.Z u (y*x) = e.Z u x := by
  let d : u.frame.native.large := ⟨y.val,hy⟩
  have he (T : R.V →ₗ[ℂ] Vec n) :
      (e.frame u).block T (y*x).val = (e.frame u).block T x.val * (e.frame u).action d⁻¹ :=
    (e.frame u).product T d x.val
  have ht : e.top u (y*x) = e.Z u x * e.bottom u (y*x) := by
    rw [top,bottom,he,he,← mul_assoc]
    exact congrArg (· * _) (e.quotient u x)
  rw [Z,ht,mul_assoc,Matrix.mul_nonsing_inv _ (e.lower_unit u (y*x)),mul_one]

theorem stabilizer : e.Z u x = e.Z u 1 ↔ x.val ∈ u.frame.native.large := by
  refine ⟨fun h ↦ inv_mem_iff.mp (e.fixes_plane u x h),fun hx ↦ ?_⟩
  simpa using e.invariant u hx 1

end GradeBasis

end BMSZ.Theory.SiegelSymGeometry
