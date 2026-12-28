import CombUnipotent.Theory.GoodIntegralOscillatorTubeRotationBlock

/-! # The unitary matrix of an arbitrary compact translation -/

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

variable (a : R.native.K)

def rotation := (e.bottom u a)ᴴ

theorem rotation_unitary : e.rotation u a ∈ Matrix.unitaryGroup (Point (Fin n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change (e.bottom u a)ᴴ * ((e.bottom u a)ᴴ)ᴴ = 1
  rw [Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp (e.bottom_unitary u a)

theorem rotated_block (x : R.native.K) (T : R.V →ₗ[ℂ] Vec n) (M : MatrixSpace n)
    (ha : ∀ v, T ((rep R a.val⁻¹).val v) = M *ᵥ T v) :
    (e.frame u).block T (x*a).val = M * (e.frame u).block T x.val := by
  change (e.frame u).block T (x.val*a.val) = _
  apply Matrix.ext
  intro r j
  simp only [(e.frame u).entry,mul_inv_rev,map_mul,Matrix.mul_apply]
  exact congrFun (ha _) r

theorem rotated (x : R.native.K) :
    e.Z u (x*a) = (e.rotation u a)ᵀ * e.Z u x * e.rotation u a := by
  have hb : e.bottom u (x*a) = e.bottom u a * e.bottom u x :=
    e.rotated_block u a x _ _ (e.rotates_lower u a)
  have ht : e.top u (x*a) = (e.rotation u a)ᵀ * e.top u x :=
    e.rotated_block u a x _ _ (e.rotates_upper u a)
  have hu : e.rotation u a * e.bottom u a = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (e.bottom_unitary u a)
  have he : e.top u (x*a) =
      (e.rotation u a)ᵀ * e.Z u x * e.rotation u a * e.bottom u (x*a) := by
    rw [ht,hb,e.quotient u x]
    simp only [mul_assoc,← mul_assoc (e.rotation u a) (e.bottom u a),hu,one_mul]
  rw [Z,he,mul_assoc,Matrix.mul_nonsing_inv _ (e.lower_unit u _),mul_one]

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
