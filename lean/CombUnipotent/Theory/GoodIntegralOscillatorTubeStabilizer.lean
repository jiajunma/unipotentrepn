import CombUnipotent.Theory.GoodIntegralOscillatorTubeTest

/-! # The base-coordinate fibre is the compact plane stabilizer -/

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

theorem distance_zero : e.distance u x = 0 ↔ x.val ∈ u.frame.native.large := by
  constructor
  · exact fun h ↦ inv_mem_iff.mp (e.fixes_plane u x (e.base_of_zero u h))
  intro hx
  have h := e.invariant u hx 1
  rw [mul_one] at h
  simp [distance,discrepancy,h]

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
