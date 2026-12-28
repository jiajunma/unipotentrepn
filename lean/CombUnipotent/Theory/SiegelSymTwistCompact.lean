import CombUnipotent.Theory.SiegelSymSectionCompact
import CombUnipotent.Theory.SiegelPowersAll

/-! # The normalized inducing character on the compact parabolic -/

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

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

abbrev intersection (u : F.Coordinates k) := u.frame.native.large.comap R.native.K.subtype

def inside (u : F.Coordinates k) (b : intersection u) : u.frame.native.large :=
  ⟨b.val.val,b.prop⟩

theorem inducing (ψ : u.frame.native.large →* ℂ) (b : intersection u) :
    Extension.restriction R.native.K.subtype (u.frame.native.char ψ) b = ψ (inside u b) := by
  let p := u.frame.native
  have h := Extension.on_compact p.closed_large continuous_subtypeVal
    (p.char_cont (ψ := 1) continuous_const) b
  have he : p.char 1 (inside u b) = 1 :=
    (SiegelCharacter.scalar_is_real _ (ψ := 1) (by simp)).trans
      ((congrArg Complex.ofReal h).trans Complex.ofReal_one)
  have eq : p.char ψ = p.char 1 * ψ := (congrArg p.char (one_mul ψ)).symm.trans
    (SiegelCharacter.twist _ _ _)
  change p.char ψ (inside u b) = _
  rw [eq,MonoidHom.mul_apply,he,one_mul]

variable (e : GradeBasis R n)
include e in
theorem orientation (b : intersection u) :
    sign u.frame.native (inside u b) = Quat.det R b.val := by
  let p := inside u b
  have hm := (e.frame u).product e.lower p (1 : R.G)
  rw [mul_one] at hm
  change (e.frame u).block e.lower b.val.val =
    (e.frame u).block e.lower (1 : R.native.K).val * (e.frame u).action p⁻¹ at hm
  have ht := congrArg Matrix.det hm
  rw [e.character,Matrix.det_mul,e.character,map_one,inv_one,one_mul,(e.frame u).det] at ht
  change (Quat.det R b.val)⁻¹ = determinant u.frame.native p⁻¹ at ht
  have he : determinant u.frame.native p = Quat.det R b.val := by
    apply inv_injective
    rw [ht]
    exact (eq_inv_of_mul_eq_one_left (by rw [← map_mul,inv_mul_cancel,map_one])).symm
  change determinant u.frame.native p / ‖determinant u.frame.native p‖ = _
  rw [he,Quat.unitary,Complex.ofReal_one,div_one]

end BMSZ.Theory.SiegelSymGeometry
